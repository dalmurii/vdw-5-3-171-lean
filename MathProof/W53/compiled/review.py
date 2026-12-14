"""Independent checks of the statements and axiom names in the final Lean module.

No worker computation is replaced by these checks. A saved report is only
a record of a run. The native assertions remain visible in the final proof.
"""
import argparse
import csv
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from datetime import datetime
from hashlib import sha256

from execute import digest, source
from join import audit, COUNT, NS, STANDARD, render, validate

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FIELDS = ('job', 'start', 'finished', 'seconds', 'output')
REPORTS = ('all_checked', 'upper', 'certification', 'no_729', 'classification',
           'exact_count', 'duplicate', 'van_der_waerden')
MAIN = 'MathProof.W53.Engine.certification'


def require(p, msg):
    if not p:
        raise ValueError(msg)


def statement_code():
    header = """import End

namespace MathProof.W53.Compiled

set_option Elab.async false

example : Census.atMost Small.values 5980 728 := upper
example : ¬ Census.atLeast Small.values 5980 729 := no_729
example : ∀ n : Nat, feasible n ↔ n < 171 := classification
example : ¬ feasible 171 := fun h => Nat.lt_irrefl 171 ((classification 171).mp h)
example : feasible 170 := (classification 170).mpr (by decide)
example : Finite.choose 728 := have_728
example : ¬ Finite.choose 729 := fun h => Nat.not_succ_le_self 728 ((exact_count 729).mp h)
example (rows : Fin 729 → Fin 171 → Bool) (valid : ∀ i, Finite.good (rows i)) :
    ∃ i j, i ≠ j ∧ rows i = rows j := duplicate rows valid
example (c : Fin 171 → Fin 5) :
    ∃ i j k : Fin 171, i.val < j.val ∧ j.val < k.val ∧ i.val + k.val = 2*j.val ∧
      c i = c j ∧ c j = c k :=
  (van_der_waerden 171).mpr (Nat.le_refl 171) c

"""
    return (header +
            ''.join(f'#print part{j:03}._native.decide.ax_1\n' for j in range(COUNT)) +
            '\nend MathProof.W53.Compiled\n')


def check_statements(work):
    env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=str(work))
    result = subprocess.run([shutil.which('lean'), '-DwarningAsError=true', '--stdin'],
                            cwd=work, input=statement_code(), text=True, capture_output=True,
                            timeout=240, env=env, encoding='utf-8')
    if result.returncode or result.stderr:
        raise ValueError(f'Type check failed: {result.stderr[:500]} {result.stdout[:600]}')
    want = [f'axiom {NS}part{j:03}._native.decide.ax_1 : decide (Engine.batch {j} = true) = true'
            for j in range(COUNT)]
    got = result.stdout.strip().splitlines()
    require(len(got) == COUNT, 'Wrong number of axiom types')
    for j, line in enumerate(got):
        require(line == want[j], f'Wrong axiom at position {j}: {line[:240]}')
    return sha256(result.stdout.encode('utf-8')).hexdigest()


def validate_program(src, output):
    expected = {MAIN: STANDARD, NS+'have_728': STANDARD}
    assumptions = STANDARD | {f'part{j:03}._native.decide.ax_1' for j in range(COUNT)}
    expected.update({NS+k: assumptions for k in REPORTS})
    audit(output, expected)
    require(src == render((HERE/'End.lean.in').read_text('utf-8')), 'Unexpected final source')


def receipts(rows):
    require(len(rows) == COUNT, 'Incomplete set of jobs')
    for j, record in enumerate(rows):
        require(int(record['job']) == j, 'Wrong or duplicate job number')
        start = datetime.fromisoformat(record['start'])
        end = datetime.fromisoformat(record['finished'])
        seconds = float(record['seconds'])
        require(start < end and abs((end-start).total_seconds()-seconds) < 2, 'Bad duration')
        require(re.fullmatch('[0-9a-f]{64}', record['output']), 'Bad output digest')
    require(len({r['output'] for r in rows}) == COUNT, 'Duplicate output digest')
    return (min(row['start'] for row in rows), max(row['finished'] for row in rows),
            round(sum(float(row['seconds']) for row in rows), 3))


def files(src):
    names = re.findall(r'^(?:public )?import (?:all )?MathProof\.(\w+)\b',
                       src.read_text('utf-8'), re.M)
    return [src] + [ROOT/'MathProof'/(name+'.lean') for name in set(names)]


def manifest():
    have = set()
    pending = [ROOT/'MathProof/W53Finite.lean']
    while pending:
        f = pending.pop()
        if f in have:
            continue
        have.add(f)
        pending.extend(files(f))
    have.update(HERE / name for name in
                ('prepare.py','execute.py','join.py','End.lean.in','Omission.lean',
                 'deps.txt','review.py','run.py'))
    return {f.relative_to(ROOT).as_posix(): digest(f) for f in sorted(have)}


def saved(dest):
    record = json.loads((dest/'record.json').read_text('utf-8'))
    require(record['files'] == manifest(), 'Source file digest mismatch')
    for path, key in record['artifacts'].items():
        require(digest(dest/path) == key, f'Artifact changed: {path}')
    with (dest/'jobs.tsv').open(encoding='ascii', newline='') as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    stats = receipts(rows)
    require(list(stats) == record['timing'], 'Clock totals changed')
    pin = json.loads((dest/'inputs.json').read_text('utf-8'))
    require(pin['source_generator'] == sha256(''.join(source(i) for i in range(COUNT)).encode()).hexdigest(),
            'Worker expressions changed')
    for name, sig in pin['sources'].items():
        require(record['files'][name] == sig, f'Input changed: {name}')
    validate_program((dest/'End.lean').read_text('utf-8'), (dest/'axioms.txt').read_text('utf-8'))
    print('Saved record matches the sources and 512 distinct jobs.')
    print('Start UTC, finish UTC, summed worker wall seconds:', *stats)
    print('This is a record check. It does not rerun Lean or remove the 512 native assumptions.')


def live(work, dest):
    validate(ROOT, work)
    validate_program((work/'End.lean').read_text('utf-8'), (work/'axioms.txt').read_text('utf-8'))
    types = check_statements(work)
    print('Checked the types of all 512 native assertions and all conclusions in Lean.')
    if dest is None:
        return
    dest.mkdir(exist_ok=False, parents=True)
    rows = [json.loads((work/f'jobdata/answer{j:03}.json').read_text()) for j in range(COUNT)]
    timing = receipts(rows)
    with (dest/'jobs.tsv').open('x', encoding='ascii', newline='') as f:
        writer = csv.DictWriter(f, fieldnames=FIELDS, delimiter='\t', extrasaction='ignore',
                                lineterminator='\n')
        writer.writeheader()
        writer.writerows(rows)
    for name in ('End.lean', 'axioms.txt'):
        shutil.copyfile(work/name, dest/name)
    shutil.copyfile(work/'jobdata/inputs.json', dest/'inputs.json')
    record = {
        'result': 'accepted by Lean 4.36.0, using compiled evaluation on 512 closed decisions',
        'theorem': NS+'certification',
        'native_axioms': COUNT,
        'standard_axioms': sorted(STANDARD),
        'timing': timing,
        'types_stdout_sha256': types,
        'end_olean_sha256': digest(work/'End.olean'),
        'artifacts': {p.name: digest(p) for p in sorted(dest.iterdir())},
        'files': manifest(),
    }
    (dest/'record.json').write_text(json.dumps(record,indent=2,sort_keys=True)+'\n',
                                    encoding='utf-8',newline='\n')
    saved(dest)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--work',type=Path)
    p.add_argument('--save-new',type=Path)
    a = p.parse_args()
    if a.work is None:
        if a.save_new:
            p.error('A new record requires --work')
        saved(HERE/'result')
    else:
        live(a.work.resolve(strict=True),a.save_new)


if __name__ == '__main__':
    main()
