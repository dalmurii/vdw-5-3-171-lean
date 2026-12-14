"""Audit the built Lean declarations. Always run from the repository root.

Default checks the exact compiler-dependent profile and reports the strict
standard-axiom verdict separately. --strict makes that verdict affect exit.
--core uses only the conditional part, the witness and the independent spec.
"""
from argparse import ArgumentParser
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".lake/build/lib/lean"
VERSION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
STANDARD = frozenset(("propext", "Classical.choice", "Quot.sound"))
BASE = "MathProof.W53."
JOB = BASE + "Compiled.part"
LEAVES = tuple(JOB + f"{i:03}" for i in range(512))
AXIOMS = tuple(n + "._native.decide.ax_1" for n in LEAVES)
V = "VanDerWaerden."
REF = "W53Reference."
AUDIT = V + "Audit."


def names(prefix, words):
    return tuple(prefix + x for x in words.split())


CORE = (names(REF, "HasMono3 P Lower Upper Monotonicity Statement")
        + names(V, """HasMono3 P monotone oneBased_iff P_iff_not_feasible witness
        witness_avoids lowerBound upperBound_of_complete threshold_of_upperBound
        threshold_of_complete""")
        + names(BASE, """Free feasible passes seed passes_free seedPasses at_least_170
        Finite.forced Finite.restrict Finite.extend Finite.back Finite.progressions
        Finite.forced_iff Finite.good Finite.choose Finite.good_iff Finite.have_728
        Finite.duplicate Finite.mono_iff
        freeSet two_largest pairBound Mask.mass Mask.representsMask Mask.covers Mask.check
        Mask.mask_score Mask.no_overlap Mask.add_up Mask.impossible Small.values Small.masks
        Small.all_checked Small.check_ok Small.inspect_ok Small.size Small.exact_stats
        Census.atMost Census.atLeast Census.cover_iff_upper Blocks.one_bound Blocks.safe
        Engine.bank Engine.estimate Engine.audit Engine.estimate_exact Engine.estimate_bound
        Engine.chosen Engine.reading Engine.listed Engine.on_list Engine.suffices_oriented
        Engine.accepts Engine.assign_one Engine.workers_begin Engine.Ready.accepted
        Engine.at_leaf Engine.tail Engine.tail_ok Engine.endFirst Engine.end_ok
        Engine.front Engine.front_ok Engine.run Engine.request Engine.trial Engine.batch
        Engine.complete Engine.coverage Engine.upper_bound Engine.no_extra Engine.certification"""))
EXTRA_CORE = (names(AUDIT, "sameProgression samePredicate sameFree lower monotonicity assumingBatches")
              + names(BASE + "Compiled.", "Segment single append have_728"))
NATIVE = (names(BASE + "Compiled.", """result all_checked upper no_729 classification
           certification exact_count duplicate van_der_waerden""")
          + names(V, "upperBound threshold")
          + names(AUDIT, "upper solution literal"))
BODIES = (names(REF, "HasMono3 P Lower Upper Monotonicity Statement")
          + names(V, "HasMono3 P witness monotone oneBased_iff lowerBound threshold_of_upperBound")
          + names(BASE, """Free feasible seed passes Finite.forced Finite.restrict Finite.extend
             Finite.good Finite.choose freeSet Mask.mass Mask.representsMask Mask.covers Mask.check
             pairBound Engine.complete Engine.batch Engine.trial Engine.request Engine.run
             Engine.accepts Engine.listed"""))
FULL_BODIES = names(V, "upperBound threshold Audit.solution Audit.literal")
PINS = "386fea6d37901f6afb11978bdafa78ee1574efe8c91b687f2bcd405337f0a0f2"


def demand(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", "utf8", newline="\n")


def profile(core):
    sections = (CORE, EXTRA_CORE, NATIVE, LEAVES, AXIOMS, BODIES, FULL_BODIES)
    contract = digest(json.dumps(sections, separators=(",", ":")).encode())
    demand(contract == PINS, "incomplete or altered declaration contract")
    standard = CORE if core else CORE + EXTRA_CORE
    expected = {n: STANDARD for n in standard}
    keys = list(standard)
    if not core:
        expected.update({n: STANDARD.union(AXIOMS) for n in NATIVE})
        expected.update({n: STANDARD.union([ax]) for n, ax in zip(LEAVES, AXIOMS, strict=True)})
        keys += list(NATIVE) + list(LEAVES)
    demand(keys and list(expected) == keys and len(keys) == len(set(keys)), "duplicate or empty contract")
    return expected


# Require a complete sequence, including declarations with no axioms.
AX_RE = re.compile(r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]+)\])(?:\n|\Z)")


def parse_dependencies(text, expected):
    demand(expected and text.strip(), "empty audit")
    full_lines(text)
    seen = {}
    pos = 0
    for name, permit in expected.items():
        rec = AX_RE.match(text, pos)
        demand(rec and rec[1] == name, f"missing or malformed dependencies: {name} at offset {pos}")
        pos = rec.end()
        atoms = [x.strip() for x in rec[2].split(",")] if rec[2] is not None else []
        got = set(atoms)
        demand(len(got) == len(atoms) and "" not in got, "duplicate or blank dependency")
        demand(got <= permit, f"unexpected axioms for {name}: {sorted(got - permit)[:3]}")
        # Every native leaf and every closed conclusion must actually use
        # precisely the requested extra axioms. Their bodies are checked too.
        demand(got - STANDARD == permit - STANDARD, "missing native computation in " + name)
        seen[name] = sorted(got)
    demand(pos == len(text) and list(seen) == list(expected), "trailing, missing or extra output")
    return seen


# LF-normalized bytes of the exact pp.all output for the pinned toolchain.
# This regression contract supplements the independent Lean type comparison.
# A change in printer behavior requires review even if the meaning is unchanged.
TRANSCRIPTS = {
    "core": {
        "types": "3bedbdb7f0a587eef3bf3d24a32efdc79a9c8a9e7be7060e28d751d638b6b879",
        "bodies": "f135f1268bc871e6dd46a0b387498e578434b16c5cab5f6dcc28b1b2fa0a594e",
    },
    "full": {
        "types": "36a4d9378690ae91b28153de40d301079a845e3c374e8246f6fb770d4f82be7e",
        "bodies": "5c9bfe9afffb9c79f86c2acccf804ebcc2175816bb494c62c1f9246dc060aa19",
    },
}


def pin_transcript(mode, tag, text):
    demand(digest(text.encode("utf8")) == TRANSCRIPTS[mode][tag], "unexpected " + tag + " transcript")
    return text


def full_lines(text):
    demand(text and text.endswith("\n"), "truncated output")
    demand(not any(t in text for t in ("\r", "\t", "⋯", "sorryAx", "\x00")), "bad or abbreviated output")
    lines = text.splitlines()
    demand(all(x and x.rstrip() == x for x in lines), "blank or trailing whitespace")
    return lines


def parse_types(text, targets):
    demand(targets and text.strip(), "no types")
    lines = full_lines(text)
    demand(sum(not line.startswith(" ") for line in lines) == len(targets), "extra output among types")
    chunks = re.split(r"(?m)(?=^@?[A-Za-z][A-Za-z0-9_.]*(?:\.\{[^}\n]*\})? : )", text)
    demand(chunks[0] == "" and len(chunks) == 1 + len(targets), "unexpected number of types")
    out = {}
    for block, name in zip(chunks[1:], targets, strict=True):
        match = re.fullmatch(r"@?" + re.escape(name) + r"(?:\.\{[^}\n]*\})? : (.+)\n", block, re.S)
        demand(match and match[1].strip() and "⋯" not in block and "sorryAx" not in block,
               "bad or incomplete type: " + name)
        out[name] = digest(block.encode("utf8"))
    demand(len(out) == len(targets), "duplicate type")
    return out


def check_native_types(text):
    lines = full_lines(text)
    demand(len(lines) == 512, "incomplete native axiom types")
    for i, (ax, line) in enumerate(zip(AXIOMS, lines, strict=True)):
        want = f"axiom {ax} : decide (MathProof.W53.Engine.batch {i} = true) = true"
        demand(line == want, f"wrong native assertion at {i}: {line[:165]}")


def check_bodies(text, targets):
    lines = full_lines(text)
    indices = [j for j, x in enumerate(lines) if not x.startswith(" ")]
    demand(targets and len(set(targets)) == len(targets) and indices and indices[0] == 0 and
           len(indices) == 2 * len(targets), "missing or extra declaration bodies")
    for name, head, body in zip(targets, indices[::2], indices[1::2], strict=True):
        match = re.fullmatch(r"(?:@\[[^\]\n]*\] )?(?:def|theorem|abbrev) ([\w.]+) : (.+)", lines[head])
        demand(match and match[1] == name and lines[body - 1].endswith(" :="), "bad header: " + name)
        demand(not re.match(r"(?:def|theorem|abbrev|axiom) ", lines[body]), "missing body: " + name)


def runtime():
    demand(Path.cwd().resolve() == ROOT, "run in the repository root")
    for key in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LEAN_OPTS", "LEAN_ARGS", "LAKE_PACKAGES_URL_MAP"):
        demand(not os.environ.get(key), "unset external " + key)
    demand((ROOT / "lean-toolchain").read_bytes() == b"leanprover/lean4:v4.36.0\n", "toolchain changed")
    lean = shutil.which("lean")
    demand(lean, "Lean is not on PATH")
    prefix = Path(subprocess.check_output([lean, "--print-prefix"], text=True).strip())
    bindir = (prefix / "bin").resolve(strict=True)
    binary = bindir / ("lean.exe" if os.name == "nt" else "lean")
    env = {k: v for k, v in os.environ.items() if k.upper() in
           {"COMSPEC", "HOME", "LANG", "LC_ALL", "NUMBER_OF_PROCESSORS", "PATH", "PATHEXT",
            "PROCESSOR_ARCHITECTURE", "SYSTEMDRIVE", "SYSTEMROOT", "TEMP", "TMP", "TMPDIR",
            "USERPROFILE", "WINDIR"}}
    env.update(LEAN_NUM_THREADS="1", LEAN_PATH=str(BUILD), PATH=str(bindir) + os.pathsep + env["PATH"])
    version = subprocess.check_output([binary, "--version"], env=env, text=True).strip()
    demand(version.startswith("Lean (version 4.36.0,") and VERSION in version, "wrong Lean release")
    return binary, env, version


def worker_receipt(j, i, pin):
    demand(type(i) is int and 0 <= i < 512 and re.fullmatch(r"[a-f0-9]{64}", pin),
           "invalid receipt coordinates")
    demand(type(j.get("job")) is int and j["job"] == i and
           type(j.get("returncode")) is int and j["returncode"] == 0 and
           j.get("pin") == pin and j.get("stderr") == "", f"incomplete job {i}")
    start = f"'{LEAVES[i]}' depends on axioms: ["
    raw = j.get("stdout")
    demand(isinstance(raw, str) and raw.startswith(start) and raw.endswith("]"), f"worker output {i}")
    atoms = [s.strip() for s in raw[len(start):-1].split(",")]
    demand(len(atoms) == 4 and set(atoms) == STANDARD.union([f"part{i:03}._native.decide.ax_1"]),
           f"worker axioms {i}")


def check_inputs(core, binary):
    proof = (ROOT / "provenance/lean-files.json").read_bytes()
    demand(digest(proof) == "10612e9cfb272f91b105de3a3f3126c8cfb9ea7764e30c855a5bc7745e67c2c6",
           "changed release source inventory")
    for row in json.loads(proof)["files"]:
        demand(row["sha256"] == digest((ROOT / row["path"]).read_bytes()), "release drift: " + row["path"])
    meta = json.loads((BUILD / "prepared.json").read_text("utf8"))
    demand(meta["tools"]["lean"] == digest(binary.read_bytes()), "Lean executable drift")
    pinned = json.loads((ROOT / "MathProof/W53/compiled/result/record.json").read_text("utf8"))
    expected = pinned["files"]
    demand(len(expected) == 36 and set(meta["inputs"]) == set(expected) |
           {"lean-toolchain", "scripts/native.py"}, "missing preparation input")
    for f, pin in meta["inputs"].items():
        demand(pin == digest((ROOT / f).read_bytes()) and pin == expected.get(f, pin), "input drift: " + f)
    stamps = ["prepared"] if core else ["prepared", "complete"]
    for stage in stamps:
        receipt = (BUILD / (stage + ".json")).read_bytes()
        demand((BUILD / (stage + ".sha256")).read_text("ascii").strip() == digest(receipt), "receipt changed")
        payload = json.loads(receipt)
        items = payload["outputs"] if stage == "prepared" else payload
        demand(items, "empty receipt")
        for f, h in items.items():
            demand(digest((BUILD / f).read_bytes()) == h, "artifact drift: " + f)
    if not core:
        demand((BUILD / "End.lean").read_bytes() == (ROOT / "MathProof/W53/compiled/result/End.lean").read_bytes(),
               "different join")
        demand({p.name for p in (BUILD / "jobdata").iterdir()} ==
               {"inputs.json", *(f"answer{i:03}.json" for i in range(512))}, "missing or extra job")
        pin = digest((BUILD / "jobdata/inputs.json").read_bytes())
        for i in range(512):
            j = json.loads((BUILD / f"jobdata/answer{i:03}.json").read_bytes())
            worker_receipt(j, i, pin)
            for ext, key in (("lean", "source"), ("olean", "output")):
                fn = f"W53Runs/B{i:03}." + ext
                demand(digest((BUILD / fn).read_bytes()) == items[fn] == j[key], f"job {i} drift")
    return {p.name: digest(p.read_bytes()) for p in (BUILD / "VanDerWaerden").glob("*.olean")}


def verify(output, core):
    expected = profile(core)
    binary, env, version = runtime()
    required = {"Definitions.olean", "Reference.olean", "LowerBound.olean", "Conditional.olean"}
    if not core:
        required |= {"UpperBound.olean", "Main.olean", "Audit.olean"}
    modules = check_inputs(core, binary)
    demand(required <= modules.keys(), "explicitly build the missing modules: " + str(required - modules.keys()))
    imports = ["VanDerWaerden.Reference", "VanDerWaerden.Conditional"] if core else ["VanDerWaerden.Audit"]
    calls = []
    output.mkdir(parents=True, exist_ok=False)

    def ask(tag, cmds):
        query = "".join(f"import {mod}\n" for mod in imports)
        query += "set_option Elab.async false\nset_option maxRecDepth 10000\n" + cmds
        src = query.encode("utf8")
        # Plain text query records are not imported or cached as Lean modules.
        (output / (tag + ".in.txt")).write_bytes(src)
        args = ["-DwarningAsError=true", "--stdin"]
        start = time.monotonic()
        r = subprocess.run([binary, *args], env=env, input=src, capture_output=True, check=False)
        stdout = r.stdout.replace(b"\r\n", b"\n")
        (output / (tag + ".out.txt")).write_bytes(stdout)
        if r.stderr:
            (output / (tag + ".err.txt")).write_bytes(r.stderr)
        calls.append(dict(argv=["lean", *args], cwd=".", stdin=tag + ".in.txt",
                          code=r.returncode, input_sha256=digest(src), stdout_lf_sha256=digest(stdout),
                          stderr_sha256=digest(r.stderr), elapsed_s=round(time.monotonic()-start, 3)))
        write_json(output / "commands.json", calls)
        demand(r.returncode == 0 and not r.stderr, "Lean diagnostics, see " + tag)
        return stdout.decode("utf8")

    def commands(command, targets):
        return "".join(f"{command} {n}\n" for n in targets)

    actual = parse_dependencies(ask("axioms", commands("#print axioms", expected)), expected)
    mode = "core" if core else "full"
    all_pp = "set_option pp.all true\n"
    type_text = ask("types", all_pp + "".join(f"#check @{n}\n" for n in expected))
    types = parse_types(pin_transcript(mode, "types", type_text), expected)
    bodies = BODIES if core else BODIES + FULL_BODIES
    body_text = ask("bodies", all_pp + "set_option pp.proofs true\n" + commands("#print", bodies))
    check_bodies(pin_transcript(mode, "bodies", body_text), bodies)
    if not core:
        check_native_types(ask("native", commands("#print", AXIOMS)))
    demand(check_inputs(core, binary) == modules, "module set changed during audit")
    rows = {}
    for name, atoms in actual.items():
        extra = set(atoms) - STANDARD
        rows[name] = dict(type_sha256=types[name], standard=sorted(set(atoms) & STANDARD),
                          native="all 512" if len(extra) == 512 else sorted(extra))
    bad = [n for n, atoms in actual.items() if set(atoms) - STANDARD]
    base = "FAIL" if bad else "PASS"
    result = dict(mode="core" if core else "full", compiled_profile="PASS", lean=version,
                  standard_only=base, transcripts=TRANSCRIPTS[mode], modules=modules, declarations=rows, contract=PINS,
                  extra_count=len(set().union(*map(set, actual.values())) - STANDARD))
    write_json(output / "result.json", result)
    print(f"{len(rows)} declarations. Expected profile PASS. Standard-only policy {base}.")
    print(f"{len(bad)} targets use native axioms. Distinct extra axioms: {result['extra_count']}.")
    return base == "PASS"


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path, help="a new audit directory")
    cli.add_argument("--core", action="store_true", help="only the kernel-only core, without a closed upper bound")
    cli.add_argument("--strict", action="store_true", help="exit 1 for any extra axiom, including native evaluation")
    opt = cli.parse_args()
    passed = verify(opt.output.resolve(), opt.core)
    sys.exit(1 if opt.strict and not passed else 0)
