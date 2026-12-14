"""Check this source snapshot and all arithmetic progressions in the witness."""
from hashlib import sha256
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def check():
    rows = (ROOT / "SHA256SUMS").read_text("ascii").splitlines()
    require(len(rows) == 60, "expected the 60 distributed inputs")
    seen = set()
    for line in rows:
        match = re.fullmatch(r"([0-9a-f]{64})  ([A-Za-z0-9_./-]+)", line)
        require(match, "malformed checksum line")
        digest, name = match.groups()
        require(not set(name.split("/")) & {"", ".", ".."}, "bad path")
        p = ROOT / name
        require(name not in seen and not p.is_symlink() and
                p.resolve().is_relative_to(ROOT) and p.is_file(), name)
        seen.add(name)
        require(sha256(p.read_bytes()).hexdigest() == digest, f"changed input {name}")
    require({"lakefile.lean", "lean-toolchain", "VanDerWaerden/Main.lean",
             "scripts/audit.py", "data/lower170.txt"} <= seen, "incomplete set")
    word = (ROOT / "data/lower170.txt").read_bytes()
    require(re.fullmatch(rb"[0-4]{170}\n", word), "invalid word")
    lean = (ROOT / "MathProof/W53.lean").read_text("utf8")
    n = int(re.search(r"⟨\((\d+) / 5 \^", lean)[1])
    require(word[:-1] == bytes(48 + n // 5 ** (i % 85) % 5 for i in range(170)),
            "Lean seed and witness disagree")
    count = 0
    for i in range(170):
        for d in range(1, (169 - i) // 2 + 1):
            require(not word[i] == word[i+d] == word[i+2*d], (i, d))
            count += 1
    require(count == 7140, "incomplete scan")
    print("PASS. 60 input checksums and 7,140 triples at length 170.")
    print("This checks neither the 171 upper bound nor the origin of this archive.")


if __name__ == "__main__":
    check()
