"""Rebuild only the SAT reduction and the indicated subproofs, in a new directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BASE = ["MathProof/W53" + suffix for suffix in
        ("", "Packing", "Bonus", "Pricing", "Mask", "Census", "Edges", "Compact")]
BASE.append("VanDerWaerden/Definitions")
LOCAL = ("BridgeBase BridgeSets BridgeCNF BridgeWeight Bridge BridgeReverseSets "
         "BridgeReverseGate BridgeDecode BridgeExact Split Domain Eliminate Box ZoneBase").split()
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
CNF = "609df5c18837d3196eb5e32cf9e11b778adb29bd784eb49171226e4e3eadfeba"


def check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def modules():
    for m in BASE:
        yield ROOT, m
    for m in LOCAL:
        yield HERE, m
    cursor = 0
    for f in sorted(HERE.glob("Z[0-9][0-9][0-9]_[0-9][0-9][0-9].lean")):
        lo, hi = map(int, f.stem[1:].split("_"))
        check(cursor == lo < hi <= 728, "missing or overlapping group")
        cursor = hi
        yield HERE, f.stem
    if (HERE / "AllZones.lean").exists():
        check(cursor == 728, "catalog groups incomplete")
        yield HERE, "AllZones"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("lean", help="path to the Lean 4.36.0 executable")
    args = parser.parse_args()
    lean = Path(args.lean).resolve(strict=True)
    version = subprocess.check_output([lean, "--version"], timeout=30).decode()
    check("version 4.36.0," in version, version)
    print(version.strip(), flush=True)
    with tempfile.TemporaryDirectory(prefix="w53replay-") as tmp:
        work = Path(tmp)
        env = dict(os.environ, LEAN_PATH=tmp, LEAN_SRC_PATH="", LEAN_NUM_THREADS="1")

        def run(*argv):
            proc = subprocess.run([lean, "-j1", "-M1564", "-s32768", *argv],
                                  cwd=work, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT, timeout=600)
            log = proc.stdout.decode("utf-8")
            if log:
                print(log.rstrip(), flush=True)
            check(proc.returncode == 0 and not any(word in log for word in
                  ("error:", "warning:", "sorryAx", "_native.")), f"failed at {argv}")
            for names in re.findall(r"depends on axioms: \[([^\]]*)\]", log):
                check({s.strip() for s in names.split(",") if s.strip()} <= ALLOWED, names)
            return log

        for directory, mod in modules():
            name = mod + ".lean"
            target = work / name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(directory / name, target)
            print(mod, flush=True)
            log = run("-o", mod + ".olean", name)
            for thm in re.findall(r"^#print axioms (\S+)", target.read_text("utf-8"), re.M):
                check("'" + thm + "'" in log, "missing audit for " + thm)
        shutil.copyfile(HERE / "Export.lean", work / "Export.lean")
        run("--run", "Export.lean", "input.cnf")
        raw = (work / "input.cnf").read_bytes().replace(b"\r\n", b"\n")
        check(hashlib.sha256(raw).hexdigest() == CNF, "DIMACS hash mismatch")
        print("Rebuilt the reduction and partial exclusions. Global UNSAT remains open.")


if __name__ == "__main__":
    main()
