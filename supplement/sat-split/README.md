# Splitting the weighted 729th-mask SAT question

**Partial verification. The global UNSAT proof remains open.**

The variables describe a subset of the 171 sites. It must avoid every
three-term arithmetic progression with positive difference, have integer
weight at least 5981 and differ from each of the 728 listed masks.
Bit 0 denotes site 1. A counterexample need not be a superset of a listed mask.

* `BridgeExact.lean` proves `W53Bridge.exact_reduction` and
  `W53Bridge.exact_unsat` in both directions. The latter identifies
  `¬ Census.atLeast Small.values 5980 729` with `query.Unsat`.
  The exported DIMACS has 51,917 clauses and maximum variable 6,857.
  The site at zero-based index i uses DIMACS variable 40*i+1.
* `Split.lean` proves soundness of an exhaustive binary split with an
  accepted LRAT certificate at each leaf. No complete tree is supplied.
* `Domain.lean` extracts a candidate mask from any SAT assignment.
  `K53.conclude` still requires a proof of `query.Unsat`.
* `Eliminate.lean` closes one region by testing its 15 forced sites.
  All sites still possible after excluding progressions have total weight
  5514. The complementary region is a premise of `first_remainder`.
* `Box.lean` proves soundness of recursive inclusion/exclusion tests.
  `ZoneBase.lean` and the `Zxxx_yyy.lean` files test extensions containing
  all but at most one selected site of a listed mask. Extra sites are
  unrestricted. The checked list indices in this snapshot are [0,192).
  These regions may overlap. Their count gives no fraction of the entire
  SAT search space.

The direct branch proofs use Lean kernel reduction and ordinary proof terms.
Neither SAT solver output nor recorded run status is an axiom. The 512 native
batch assertions of the separate compiled proof are outside this import graph.

## Reproduction

From this directory, run the following with Python 3.11 or later and the repository's
pinned Lean toolchain.

```sh
python replay.py /path/to/lean
```

The script uses an empty temporary directory, one Lean process at a time,
one Lean worker and a 1564 MiB Lean memory setting. It rebuilds the nine
shared sources from the repository root, checks the printed axiom lists
and compares the SHA-256 of the exported DIMACS with LF endings. Exporting
text is a separate reproducibility check. It supplies no proof of UNSAT.
