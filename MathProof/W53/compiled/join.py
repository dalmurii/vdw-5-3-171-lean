"""Combine the 512 Lean proofs and verify their precise axiom dependencies.

Run in the work directory with --root pointing to the source package.
All leaf modules must be present. No dynamic library is loaded at the join.
"""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
from execute import source, digest

COUNT = 512
NS = 'MathProof.W53.Compiled.'
STANDARD = {'propext', 'Classical.choice', 'Quot.sound'}


def validate_lean(inputs):
    lean = Path(shutil.which('lean')).resolve(strict=True)
    if digest(lean) != inputs['executable']:
        raise ValueError('Use the Lean executable that checked the leaves')
    return lean


def validate(root, folder=Path('.')):
    inputs_file = folder/'jobdata/inputs.json'
    data = json.loads(inputs_file.read_text())
    pin = digest(inputs_file)
    for relative, expected in data['sources'].items():
        src = root / relative
        if digest(src) != expected:
            raise ValueError(f'Source changed: {relative}')
        if (folder/relative).exists() and (folder/relative).read_text('utf8') != src.read_text('utf8'):
            raise ValueError(f'Source different: {relative}')
    for relative, expected in data['modules'].items():
        if digest(folder/relative) != expected:
            raise ValueError(f'Compiled module changed: {relative}')
    if sha256(''.join(source(j) for j in range(COUNT)).encode()).hexdigest() != data['source_generator']:
        raise ValueError('Generation policy changed')
    answers = folder/'jobdata'
    present = {f.name for f in answers.glob('answer*.json')}
    wanted = {f'answer{j:03}.json' for j in range(COUNT)}
    if present != wanted:
        raise ValueError(f'Expected exactly jobs 0..511, missing {sorted(wanted-present)[:5]},'
                         f' extra {sorted(present-wanted)[:5]}')
    for j in range(COUNT):
        src = folder/f'W53Runs/B{j:03}.lean'
        obj = src.with_suffix('.olean')
        receipt = json.loads((answers/f'answer{j:03}.json').read_text())
        key = f'part{j:03}'
        ok = (receipt['pin'] == pin and receipt['job'] == j and receipt['returncode'] == 0
              and src.read_text('utf8') == source(j) and digest(src) == receipt['source']
              and digest(obj) == receipt['output'] and not receipt['stderr'])
        if not ok:
            raise ValueError(f'Input or result mismatch for job {j}')
        audit(receipt['stdout'], {NS+key: STANDARD | {key+'._native.decide.ax_1'}})
    return data


def render(template):
    imports = []
    segments = []

    def tree(lo, hi):
        if lo+1 == hi:
            imports.append(f'import W53Runs.B{lo:03}')
            return f'(single {lo} part{lo:03})'
        mid = (lo+hi)//2
        expr = f'(append {tree(lo,mid)} {tree(mid,hi)})'
        if hi-lo < 16:
            return expr
        key = 'result' if hi-lo == COUNT else f'range_{lo}_{hi}'
        segments.append(f'theorem {key} : Segment {lo} {hi} :=\n  {expr[1:-1]}')
        return key

    tree(0, COUNT)
    return template.replace('-- @imports', '\n'.join(imports)).replace('-- @segments', '\n\n'.join(segments))


def audit(output, expected):
    reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", output)
    if len(reports) != len(expected) or {name for name, _ in reports} != expected.keys():
        raise ValueError(f'Wrong axiom report: {output[:500]}')
    for name, items in reports:
        actual = [t.strip() for t in items.split(',')]
        if len(actual) != len(expected[name]) or set(actual) != expected[name]:
            raise ValueError(f'Wrong assumptions of {name}: {sorted(set(actual)^expected[name])[:6]}')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root', type=Path, required=True)
    a = p.parse_args()
    root = a.root.resolve(strict=True)
    data = validate(root)
    lean = validate_lean(data)
    template = (root/'MathProof/W53/compiled/End.lean.in').read_text('utf8')
    out = Path('End.lean')
    out.write_text(render(template), encoding='utf-8', newline='\n')
    env = dict(os.environ, LEAN_PATH=str(Path.cwd()), LEAN_NUM_THREADS='1')
    r = subprocess.run([lean, '-DwarningAsError=true', '-o', 'End.olean', out], env=env,
                       capture_output=True, text=True, encoding='utf-8', timeout=600)
    if r.returncode or r.stderr:
        raise RuntimeError(f'Lean refused the join: {r.stderr[:800]} {r.stdout[:1200]}')
    expected = {'MathProof.W53.Engine.certification': STANDARD, NS+'have_728': STANDARD}
    all_axioms = STANDARD | {f'part{j:03}._native.decide.ax_1' for j in range(COUNT)}
    for name in ('all_checked', 'upper', 'certification', 'no_729', 'classification',
                 'exact_count', 'duplicate', 'van_der_waerden'):
        expected[NS+name] = all_axioms
    audit(r.stdout, expected)
    Path('axioms.txt').write_text(r.stdout, encoding='utf8', newline='\n')
    print('Lean accepted all 512 worker theorems, the 728 upper bound,',
          'the exclusion of a 729th set and the classification.')
    print('The conditional theorem uses 3 standard axioms.')
    print('The final result uses 3 standard axioms and 512 native computation axioms.')
    print('End.lean SHA-256', digest(out))


if __name__ == '__main__':
    main()
