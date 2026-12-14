# Five colours and three-term progressions in Lean

**Computer-assisted proof candidate for $W(5,3)=171$ using native evaluation.**

This source snapshot invites independent review. The upper bound and the exact threshold use 512 native decisions. A check restricted to standard Lean axioms rejects those dependencies. The remaining obligation for a proof using only standard axioms is the completeness of the list of high-weight progression-free sets.

## Kernel verification in progress

The [SAT supplement](supplement/sat-split/README.md) proves in Lean that a
729th qualifying mask exists if and only if a specific Boolean formula is
satisfiable. [The equivalence](supplement/sat-split/BridgeExact.lean) and
[the partial exclusions](supplement/sat-split/Eliminate.lean) use only
standard axioms. **Global unsatisfiability remains open on this path.**
The supplement does not discharge the 512 native decisions in the main proof.

Run `python -I -B -X utf8 supplement/sat-split/replay.py /path/to/lean`
with the pinned Lean executable for a separate, single-worker source replay.
The fast checks below cover the original 60 inputs. The supplement has
[its own source hashes and partial results](supplement/sat-split/progress.json).

## Paper

Jeongmu Ryu, *A weighted search for the van der Waerden number $W(5,3)$*.

[Read the preprint (PDF, 7 pages)](paper/W53-paper.pdf) · [LaTeX source](paper/main.tex) · [Lean revision cited in the paper](https://github.com/nogongpal-pixel/vdw-5-3-171-lean/tree/f4de88dbbfa22884577139a70957d38ee09e7eb4)

## Statement

For a natural number $n$, [`P n`](VanDerWaerden/Definitions.lean) says that every function from $\{1,\ldots,n\}$ to five colours has three equally spaced positions of one colour. The three positions must be distinct. A colouring can omit colours. Lean uses zero-based indices and natural number arithmetic.

```lean
VanDerWaerden.threshold : ∀ n : Nat, VanDerWaerden.P n ↔ 171 ≤ n
```

The [expanded statement](VanDerWaerden/Audit.lean) can be read without the internal search definitions. The [main theorem](VanDerWaerden/Main.lean) has no explicit premises. Its dependency on native evaluation enters through the [upper bound](VanDerWaerden/UpperBound.lean).

| Result | Evidence in this snapshot |
| --- | --- |
| [A five-colouring of 170 positions](VanDerWaerden/LowerBound.lean) avoids all 7,140 triples | Standard Lean axioms |
| [Monotonicity](VanDerWaerden/Definitions.lean) and [the implication from success of all 512 batches](VanDerWaerden/Conditional.lean) | Standard Lean axioms |
| [The 728 masks](MathProof/W53Compact.lean) qualify, and the weight inequalities exclude a colouring if the list is exhaustive | Standard Lean axioms |
| [No 729th distinct qualifying mask](MathProof/W53/compiled/result/End.lean), the upper bound at 171 and the threshold | Lean with 512 additional native evaluation axioms |

A qualifying set lies in the 171 positions, contains no nonconstant three-term arithmetic progression and has total weight at least 5,981. The weights sum to 30,000. For the two heaviest colour classes with weights $A\ge B$, we have $A+4B\ge 30{,}000$. The first class qualifies. If the list is exhaustive, $A\le 6{,}077$, so $B\ge 5{,}981$ too. This forces $A+B\ge 12{,}000$ while two disjoint listed sets have combined weight at most 11,999.

## Reproduce

Use a clean copy, the [pinned Lean 4.36.0 toolchain](lean-toolchain) with Lake and leanc, and Python 3.11 or later. No external Lake packages are required. Read [lakefile.lean](lakefile.lean) and [the build driver](scripts/native.py) before running any build. The full build compiles and runs native code. Use an isolated environment without credentials, external Lean settings, pre-existing build products or cached job receipts. Run all commands from this directory. Use a new output directory for each audit.

### Fast checks

```sh
python -I -B -X utf8 scripts/check.py
python -B -X utf8 MathProof/W53/compiled/review.py
```

The first command checks the source manifest and the explicit 170-digit witness. The second checks the preserved job record against the sources. Neither runs the 512 searches.

### Standard-axiom portion

```sh
lake build +VanDerWaerden.Conditional +VanDerWaerden.Reference
python -I -B -X utf8 scripts/audit.py ../audit-core --core --strict
```

The expected result is `standard_only=PASS` with zero extra axioms. This covers the lower bound and a conditional threshold theorem.

### Full computation

This may take many hours. Set `W53_WORKERS` to `1` for one search worker at a time. In PowerShell use `$env:W53_WORKERS = '1'`. In a POSIX shell use `export W53_WORKERS=1`. The default is four. Lake can use the full path to Python in `W53_PYTHON`.

```sh
lake build
lake build +VanDerWaerden.Main +VanDerWaerden.Audit
python -I -B -X utf8 scripts/audit.py ../audit-full --strict
```

The full strict audit is **expected to exit with code 1**. Inspect `../audit-full/result.json`. The recorded profile has `compiled_profile=PASS`, `standard_only=FAIL` and `extra_count=512`. A missing report, a different profile, an interrupted computation or an unrelated error does not reproduce this result. Replaying a proof with the same axioms cannot validate the truth of the additional native assertions. The [job generator](MathProof/W53/compiled/execute.py) and [coverage theorem](MathProof/W53Coverage.lean) are included for review.

## Attribution and scope

The [lower-bound word](data/lower170.txt) matches the [existing certificate in Leaps in Bounds](https://github.com/daniel-munro/leaps-in-bounds/blob/87d8d597dd8dd04c031cc8b365a61e56959925ca/certificates/van-der-waerden/van-der-waerden-5-3-lower-171.yml). Its [MIT notice](provenance/leaps-in-bounds/LICENSE) is retained for that material. No new project-wide licence is granted by this snapshot.

AI assistants contributed to the search, formalization, testing and preparation of these files. This release makes no claim of human peer review or priority. It contains the Lean proof candidate, its reproduction inputs and a separate SAT supplement.
