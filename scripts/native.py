"""Build and validate the original W53 computation as a Lake prerequisite.

Run in a clean checkout. A partial set of jobs can be resumed with the same
inputs. A stale or incomplete preparation is an error; use a fresh checkout.
"""

from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
SCRIPTS = ROOT / "MathProof/W53/compiled"
WORK = ROOT / ".lake/build/lib/lean"
sys.path.insert(0, str(SCRIPTS))
from review import manifest  # noqa: E402
from execute import digest  # noqa: E402


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def pin(stage, data, *, new):
    """Bind Lake's trace to both sides of the computation."""
    receipt = WORK / f"{stage}.json"
    stamp = WORK / f"{stage}.sha256"
    text = json.dumps(data, indent=2, sort_keys=True) + "\n"
    fingerprint = sha256(text.encode("utf8")).hexdigest() + "\n"
    if new:
        with receipt.open("x", encoding="utf8", newline="\n") as f:
            f.write(text)
        with stamp.open("x", encoding="ascii", newline="\n") as f:
            f.write(fingerprint)
    else:
        require(receipt.read_text("utf8") == text and stamp.read_text("ascii") == fingerprint,
                f"Changed {stage} inputs or outputs. Use a fresh checkout.")


def files(paths):
    return {p.relative_to(WORK).as_posix(): digest(p) for p in sorted(paths)}


def prepare(bindir, run):
    before = manifest()
    before.update({p: digest(ROOT / p) for p in ("lean-toolchain", "scripts/native.py")})
    tools = {tool: digest(bindir / (tool + (".exe" if os.name == "nt" else "")))
             for tool in ("lean", "leanc")}
    new = not WORK.exists()
    if new:
        run("prepare.py", WORK, "--lean-bin", bindir)
    ext = ".dll" if os.name == "nt" else ".dylib" if sys.platform == "darwin" else ".so"
    artifacts = [WORK / ("Compiled" + ext), WORK / "lean-toolchain"]
    artifacts += [WORK / name for name in
                  ("execute.py", "join.py", "deps.txt", "End.lean.in", "Omission.lean")]
    artifacts.extend(p for p in (WORK / "MathProof").iterdir() if p.is_file())
    for name in before:
        if name.startswith("MathProof/") and name.endswith(".lean") and "/compiled/" not in name:
            require(digest(WORK / name) == before[name], "Source mismatch: " + name)
            require((WORK / name).with_suffix(".olean").is_file(), "Missing module: " + name)
    pin("prepared", {"inputs": before, "tools": tools, "outputs": files(artifacts)}, new=new)


def complete(bindir, run):
    new = not (WORK / "complete.json").exists()
    if new:
        require(not (WORK / "pause-after-jobs").exists(), "Paused. Remove pause-after-jobs to continue.")
        run("run.py", WORK, "--resume", "--workers", os.environ.get("W53_WORKERS", "4"),
            "--lean-bin", bindir)
        require(not (WORK / "pause-after-jobs").exists(), "The computation was paused.")
    else:
        # This rechecks all job receipts, generated source, reported axioms and
        # conclusion types without recomputing successful native jobs.
        run("review.py", "--work", WORK)
    artifacts = [WORK / f for f in ("prepared.sha256", "End.lean", "End.olean", "axioms.txt")]
    for directory in ("jobdata", "W53Runs"):
        artifacts.extend(p for p in (WORK / directory).iterdir() if p.is_file())
    pin("complete", files(artifacts), new=new)


def main():
    require(sys.version_info >= (3, 11), "Use Python 3.11 or newer.")
    require(len(sys.argv) == 3 and sys.argv[1] in ("prepared", "complete"), "Run via lake build.")
    bindir = Path(sys.argv[2]).resolve(strict=True)
    require(Path.cwd().resolve() == ROOT and WORK.resolve() == WORK, "Unexpected build directory.")
    env = {k: v for k, v in os.environ.items() if not k.startswith(("LEAN", "LAKE", "PYTHON"))}
    env.update(PATH=str(bindir) + os.pathsep + env["PATH"], PYTHONNOUSERSITE="1", PYTHONUTF8="1")

    def run(script, *args):
        subprocess.run([sys.executable, "-B", "-X", "utf8", SCRIPTS / script, *args],
                       cwd=ROOT, env=env, check=True)

    if sys.argv[1] == "prepared":
        prepare(bindir, run)
    else:
        complete(bindir, run)


if __name__ == "__main__":
    main()
