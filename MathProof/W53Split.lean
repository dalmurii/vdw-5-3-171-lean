module
public import MathProof.W53Coverage
import all MathProof.W53Coverage

/-!
# Splitting the two-pass front search

`Engine.front` branches at every visited site: it recurses on the branch
that includes the site (which may hand over to the second pass through
`endFirst`) and then on the branch that skips it.  `front_ok` proves the
search by induction over the remaining sites, applying its induction
hypothesis separately to those two branches.

`front_unfold` is the one-step unfolding at an internal node: under the
local guards the node's Bool is the conjunction of the include branch
(accepted worker recurses with `k+1`) and the skip branch (recurses with
`k`).  `front_ok`'s induction step is the step from those two branch
hypotheses to the node hypothesis, which is the split of the search.
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 400000

variable {sv : Sites} {p : Bool} {n : Nat} {l r a b c e u v ev od lo hi k : W} {f : Nat}

/-- One-step unfolding of `front` at an internal node for worker `j`,
with the three terminal guards false.  The remaining `if`s are the side
of the axis and the arm; each recursive call is one branch. -/
theorem front_unfold (j : Nat) (endp : (l ||| r == 0) = false)
    (high : (f + estimate (bank p) l r < 2991) = false)
    (small : (!small (next (l ||| r))) = false) :
    front (worker p j) (n+1) l r a b c e u v ev od lo hi k f =
      (let d := next (l ||| r)
       let m := flag d
       let side := r &&& m != 0
       let j1 : W := if side = true then (43:W)+d else (42:W)-d
       let i : W := j1 >>> 1
       let q : W := i + ix p
       let t : W := flag i
       let leftbit := j1 &&& 1 == 0
       let g : W := if leftbit = true then od else ev
       let ev' : W := if leftbit = true then ev ||| t else ev
       let od' : W := if leftbit = true then od else od ||| t
       let lo' : W := lo ||| (g <<< q)
       let hi' : W := hi ||| (g >>> ((43:W)-q))
       let s' : Nat := f + atKey (bank p).rate j1
       if side = true then
         let h := r ^^^ m
         (!accepts (worker p j) k a (b ||| m) ||
           front (worker p j) n (l &&& ~~~(farBan d (source u))) (h &&& ~~~(nearBan d e a))
             a (b ||| m) c (e ||| flag ((42:W)-d)) u (v ||| packedBit d)
             ev' od' lo' hi' (k+1) s') &&
         front (worker p j) n l h a b c e u v ev od lo hi k f
       else if l &&& m != 0 then
         let h := l ^^^ m
         (!accepts (worker p j) k (a ||| m) b ||
           front (worker p j) n (h &&& ~~~(nearBan d c b)) (r &&& ~~~(farBan d (source v)))
             (a ||| m) b (c ||| flag ((42:W)-d)) e (u ||| packedBit d) v
             ev' od' lo' hi' (k+1) s') &&
         front (worker p j) n h r a b c e u v ev od lo hi k f
       else false) := by
  have h1 : (worker p j).axis = p := worker_parity p j
  have h2 : (worker p j).first = bank p := worker_first p j
  have h := front.eq_2 (worker p j) l r a b c e u v ev od lo hi k f n
  rw [h1, h2] at h
  rw [h]
  rw [ite_eq_right (show ¬ ((l ||| r == 0) = true) from by simp [endp])]
  have hh : ¬ (f + estimate (bank p) l r < 2991) := by
    intro hc; rw [high] at hc; exact Bool.noConfusion hc
  rw [ite_eq_right hh]
  have e3 : ¬ ((!MathProof.W53.Engine.small (next (l ||| r))) = true) := by
    intro hc; rw [small] at hc; exact Bool.noConfusion hc
  dsimp only
  rw [ite_eq_right e3]

end MathProof.W53.Engine
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-!
## Node state and branch stepping

`Ctx` bundles the `front` arguments of one node.  `incCtx`/`skipCtx` are
the branch states after unfolding `front` at that node, and
`front_node_right`/`front_node_left` say the node's `front` value for a
worker is the conjunction of the accepted include branch (counter `k+1`)
and the skip branch (counter `k`), by `front_unfold`.

Note on `Ready`: for `k ≤ 4` the definition equals `∀ j < 256, f j = true`,
and at `k = 4` the include branch's `Ready (k+1)` is the existential form,
so a node's `Ready` hypothesis is not the conjunction of its branches'
`Ready` hypotheses at `k = 4`.  A bottom-up certificate for the tree must
therefore check `k = 4` nodes at the `∀`-level; above `k = 4` the two
branch hypotheses combine by `Ready` plumbing.
-/

/-- Node state before deciding the next site. -/
structure Ctx where
  p : Bool
  n : Nat
  l : W
  r : W
  a : W
  b : W
  c : W
  e : W
  u : W
  v : W
  evb : W
  odb : W
  lo : W
  hi : W
  k : W
  f : Nat

/-- `Ready k (fun j => front (worker p j) n l r a b c e u v evb odb lo hi k f)`. -/
def NodeOK (c : Ctx) : Prop :=
  Ready c.k (fun j => front (worker c.p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f)

/-- The include branch state at a node (accepted worker, `k+1`). -/
def incCtx (c : Ctx) : Ctx :=
  let d := next (c.l ||| c.r)
  let m := flag d
  let side := (c.r &&& m != 0) = true
  let j0 : W := if side then (43:W)+d else (42:W)-d
  let i : W := j0 >>> 1
  let q : W := i + ix c.p
  let t : W := flag i
  let g : W := if (j0 &&& 1 == 0) = true then c.odb else c.evb
  let ev' : W := if (j0 &&& 1 == 0) = true then c.evb ||| t else c.evb
  let od' : W := if (j0 &&& 1 == 0) = true then c.odb else c.odb ||| t
  let s' : Nat := c.f + atKey (bank c.p).rate j0
  if side then
    { c with n := c.n - 1, l := c.l &&& ~~~(farBan d (source c.u)),
             r := (c.r ^^^ m) &&& ~~~(nearBan d c.e c.a),
             b := c.b ||| m, e := c.e ||| flag ((42:W)-d),
             v := c.v ||| packedBit d, evb := ev', odb := od',
             lo := c.lo ||| (g <<< q), hi := c.hi ||| (g >>> ((43:W)-q)),
             k := c.k + 1, f := s' }
  else
    { c with n := c.n - 1, l := (c.l ^^^ m) &&& ~~~(nearBan d c.c c.b),
             r := c.r &&& ~~~(farBan d (source c.v)),
             a := c.a ||| m, c := c.c ||| flag ((42:W)-d),
             e := c.e, u := c.u ||| packedBit d, evb := ev', odb := od',
             lo := c.lo ||| (g <<< q), hi := c.hi ||| (g >>> ((43:W)-q)),
             k := c.k + 1, f := s' }

/-- The skip branch state at a node (same worker, `k`). -/
def skipCtx (c : Ctx) : Ctx :=
  let d := next (c.l ||| c.r)
  let m := flag d
  if (c.r &&& m != 0) = true then { c with n := c.n - 1, r := c.r ^^^ m }
  else { c with n := c.n - 1, l := c.l ^^^ m }

end MathProof.W53.Engine
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-!
`Cert` is designed so that `cert_ok` is a straight structural induction
matching `front_ok`: the leaf case is the `zero`/terminal-guard case,
and the node case is the `succ` case's split into include and skip.
The only place a `Ctx`'s numeric fields need to be tied back to the
`front` call is `NodeOK`, which is the `Ready` proposition itself.
-/

/-- The node's `front` predicate for one worker, split on the side of the
chosen site: the accepted include call and the skip call are the two
conjuncts, each landing in the `incCtx`/`skipCtx` branch state. -/
theorem front_node_right (c : Ctx) (j m : Nat) (hn : c.n = m + 1)
    (endp : (c.l ||| c.r == 0) = false)
    (high : (c.f + estimate (bank c.p) c.l c.r < 2991) = false)
    (small : (!small (next (c.l ||| c.r))) = false)
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = true) :
    front (worker c.p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f =
      ((!accepts (worker c.p j) c.k c.a (c.b ||| flag (next (c.l ||| c.r))) ||
          front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
            (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
            (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f) &&
       front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
         (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
         (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f) := by
  rw [hn]
  rw [front_unfold (p := c.p) (n := m) (l := c.l) (r := c.r) (a := c.a) (b := c.b)
      (c := c.c) (e := c.e) (u := c.u) (v := c.v) (ev := c.evb) (od := c.odb)
      (lo := c.lo) (hi := c.hi) (k := c.k) (f := c.f) (j := j) endp high small]
  dsimp only [incCtx, skipCtx]
  simp only [hr, ite_true]
  rw [hn, Nat.add_sub_cancel]

theorem front_node_left (c : Ctx) (j m : Nat) (hn : c.n = m + 1)
    (endp : (c.l ||| c.r == 0) = false)
    (high : (c.f + estimate (bank c.p) c.l c.r < 2991) = false)
    (small : (!small (next (c.l ||| c.r))) = false)
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = false)
    (hl : (c.l &&& flag (next (c.l ||| c.r)) != 0) = true) :
    front (worker c.p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f =
      ((!accepts (worker c.p j) c.k (c.a ||| flag (next (c.l ||| c.r))) c.b ||
          front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
            (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
            (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f) &&
       front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
         (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
         (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f) := by
  rw [hn]
  rw [front_unfold (p := c.p) (n := m) (l := c.l) (r := c.r) (a := c.a) (b := c.b)
      (c := c.c) (e := c.e) (u := c.u) (v := c.v) (ev := c.evb) (od := c.odb)
      (lo := c.lo) (hi := c.hi) (k := c.k) (f := c.f) (j := j) endp high small]
  dsimp only [incCtx, skipCtx]
  simp only [hr, hl, ite_true, ite_false, Bool.false_eq_true]
  rw [hn, Nat.add_sub_cancel]

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-!
### Combining branch facts into the node fact

`Ready k f` is `(∀ j < 256, f j = true) ∨ (4 < k.toNat ∧ ∃ j < 256, f j = true)`.
For `k ≤ 4` the second disjunct is vacuous.  At `k = 4` the include branch
lives at `k+1 = 5`, whose `Ready` is existential; the node needs the
universal form, so a certificate must close `k = 4` nodes directly.
-/

variable {s : Sites} {p : Bool} {n : Nat} {l r a b c e u v ev od lo hi k : W} {f : Nat}

/-- For `k ≤ 4`, `Ready k f` is the universal statement. -/
theorem ready_all_of_le4 (hk : k.toNat ≤ 4) (j : Nat) (hj : j < 256)
    (h : Ready k F) : F j = true := by
  rcases h with all | ⟨gt, _⟩
  · exact all j hj
  · exact absurd gt (by omega)

variable {F G : Nat → Bool}

/-- Universal form: if every worker satisfies the fact, the node is ready. -/
theorem ready_of_all (h : ∀ j, j < 256 → F j = true) : Ready k F := .inl h

/-- At `k` with `4 < k`, one witness suffices. -/
theorem ready_of_witness (hk : 4 < k.toNat) (j : Nat) (hj : j < 256) (h : F j = true) :
    Ready k F := .inr ⟨hk, j, hj, h⟩

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

variable {s : Sites} {p : Bool} {n : Nat} {l r a b c e u v ev od lo hi k : W} {f : Nat}

/-- Side-right combine: if the include branch is accepted-or-true at the
`universal` level (`k ≤ 4`, i.e. `∀ j`), and the skip branch is `Ready k`,
then the node is `Ready k`. -/
theorem combine_right_univ (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = true)
    (incall : ∀ j, j < 256 →
      (!accepts (worker c.p j) c.k c.a (c.b ||| flag (next (c.l ||| c.r))) ||
        front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
          (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
          (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f) = true)
    (skipall : ∀ j, j < 256 →
      front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
        (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
        (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f = true) :
    c.k.toNat ≤ 4 → Ready c.k (fun j => front (worker c.p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f) := by
  intro hk
  refine ready_of_all (fun j hj => ?_)
  have hline := front_node_right c j m hn
    (by simpa using endp) (by simpa using high) (by simpa using small) hr
  rw [hline]
  simp only [Bool.and_eq_true]
  exact ⟨incall j hj, skipall j hj⟩


/-- Side-left combine at the universal level. -/
theorem combine_left_univ (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = false)
    (hl : (c.l &&& flag (next (c.l ||| c.r)) != 0) = true)
    (incall : ∀ j, j < 256 →
      (!accepts (worker c.p j) c.k (c.a ||| flag (next (c.l ||| c.r))) c.b ||
        front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
          (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
          (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f) = true)
    (skipall : ∀ j, j < 256 →
      front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
        (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
        (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f = true) :
    c.k.toNat ≤ 4 → Ready c.k (fun j => front (worker c.p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f) := by
  intro hk
  refine ready_of_all (fun j hj => ?_)
  have hline := front_node_left c j m hn
    (by simpa using endp) (by simpa using high) (by simpa using small) hr hl
  rw [hline]
  simp only [Bool.and_eq_true]
  exact ⟨incall j hj, skipall j hj⟩

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-!
### Existential level: `4 < k`

When `4 < k`, `Ready k F` only needs one witness worker.  The node's
witness must also satisfy the skip branch; the include part can be
witnessed by any accepted worker or by the include branch's own witness.
The cleanest split hypothesis is therefore at the level of the
`NodeOK`-after-rewrite statement itself: for one worker `j`, both the
`accepts ∨ include` part and the skip part hold.
-/

/-- At `4 < k`, a single worker witnessing both conjuncts of the node
value makes the node `Ready`. -/
theorem combine_right_exi (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : 4 < c.k.toNat) (j : Nat) (hj : j < 256)
    (h : ((!accepts (worker c.p j) c.k c.a (c.b ||| flag (next (c.l ||| c.r))) ||
        front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
          (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
          (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f) &&
       front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
         (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
         (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f) = true) :
    Ready c.k (fun j => front (worker c.p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f) := by
  refine ready_of_witness hk j hj ?_
  have hline := front_node_right c j m hn
    (by simpa using endp) (by simpa using high) (by simpa using small) hr
  rw [hline]
  exact h

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-!
### The root state and the top-level split theorem

The root `Ctx` of `Engine.run` has `n = 86`, `l = 8796093022207`,
`r = splitMask p`, `k = 0`, `f = 0`, and all other fields `0`.  A split
certificate proves `NodeOK` at the root from per-node local facts.
-/

/-- The `front` call at the root of `Engine.run`. -/
def rootCtx (p : Bool) : Ctx :=
  ⟨p, 86, 8796093022207, splitMask p, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- `NodeOK (rootCtx p)` is exactly `Ready 0 (fun j => run (request p 256 j))`. -/
theorem rootCtx_nodeOK (p : Bool) :
    NodeOK (rootCtx p) = Ready 0 (fun j => run (request p 256 j)) := by
  unfold NodeOK rootCtx
  simp only [request_worker]
  rfl

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-- `NodeOK (rootCtx p)` is `Ready 0 (fun j => run (worker p j))`. -/
theorem rootCtx_ready (p : Bool) :
    NodeOK (rootCtx p) = Ready 0 (fun j => run (worker p j)) := by
  rw [rootCtx_nodeOK p]
  simp only [request_worker]

/-- From the two root facts one recovers `Engine.complete`. -/
theorem complete_of_roots
    (h0 : NodeOK (rootCtx false)) (h1 : NodeOK (rootCtx true)) :
    complete := by
  intro n hn
  have hr : Ready 0 (fun j => run (worker (n%2 == 1) j)) := by
    cases h : (n%2 == 1)
    · exact (rootCtx_ready false).symm ▸ h0
    · exact (rootCtx_ready true).symm ▸ h1
  have hj : n/2 < 256 := by omega
  rcases hr with all | ⟨gt, _⟩
  · have hw : run (worker (n%2 == 1) (n/2)) = true := all (n/2) hj
    simp only [batch, trial]
    rwa [request_worker]
  · exact absurd gt (by decide)

end MathProof.W53.Engine

namespace MathProof.W53.Engine

/-!
### The induction principle for a split tree

Concrete facts at a node:
* `k < 4`: `Ready k = ∀ j`.  `accepts` is true for all workers (since
  `k ≠ 4`), so the node is `∀ j skipFact j` — exactly the skip child's
  `Ready k`.
* `k = 4`: `Ready 4 = ∀ j`; the include part is needed only for the single
  worker `j0 = mixing a b &&& 255` that `accepts` selects.
* `k > 4`: `Ready k` needs only one witness `j` satisfying both parts.
-/

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

theorem accepts_true_of_ne4 {p : Bool} {j : Nat} {k a b : W} (hk : k ≠ 4) :
    accepts (worker p j) k a b = true := by
  unfold accepts worker
  simp [hk]

theorem accepts_four {p : Bool} {j : Nat} {a b : W} :
    accepts (worker p j) 4 a b = ((mixing a b &&& 255) == word j) := by
  unfold accepts worker
  simp

/-- `k < 4`: the node is ready iff its skip branch is ready (every worker
is accepted, so the include part is trivial). -/
theorem combine_lt4_right (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : c.k.toNat < 4)
    (incall : ∀ j, j < 256 →
      front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
        (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
        (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f = true)
    (skipall : ∀ j, j < 256 →
      front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
        (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
        (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f = true) :
    NodeOK c := by
  refine combine_right_univ c m hn endp high small hr ?_ skipall (by omega)
  intro j hj
  have hkne : c.k ≠ 4 := by intro h; rw [h] at hk; exact absurd hk (by decide)
  rw [accepts_true_of_ne4 hkne]
  simp only [Bool.not_true, Bool.false_or]
  exact incall j hj

/-- `k = 4` with the right-side arm: the node needs the skip branch's
universal fact and the include value for the single accepted worker. -/
theorem combine_k4_right (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : c.k.toNat = 4)
    (skipall : ∀ j, j < 256 →
      front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
        (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
        (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f = true)
    (inc0 : ∀ j : Nat, j < 256 →
      (mixing c.a (c.b ||| flag (next (c.l ||| c.r))) &&& 255) == word j →
      front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
        (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
        (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f = true) :
    NodeOK c := by
  refine combine_right_univ c m hn endp high small hr ?_ skipall (by omega)
  intro j hj
  have hk4 : c.k = 4 := UInt64.toNat_inj.mp (by rw [hk]; rfl)
  rw [hk4]
  simp only [accepts_four]
  by_cases h : ((mixing c.a (c.b ||| flag (next (c.l ||| c.r))) &&& 255) == word j) = true
  · simp only [h, Bool.not_true, Bool.false_or]
    exact inc0 j hj h
  · simp only [h, Bool.not_false, Bool.true_or]

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-- `k < 4`, left side. -/
theorem combine_lt4_left (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = false)
    (hl : (c.l &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : c.k.toNat < 4)
    (incall : ∀ j, j < 256 →
      front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
        (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
        (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f = true)
    (skipall : ∀ j, j < 256 →
      front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
        (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
        (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f = true) :
    NodeOK c := by
  refine combine_left_univ c m hn endp high small hr hl ?_ skipall (by omega)
  intro j hj
  have hkne : c.k ≠ 4 := by intro h; rw [h] at hk; exact absurd hk (by decide)
  rw [accepts_true_of_ne4 hkne]
  simp only [Bool.not_true, Bool.false_or]
  exact incall j hj

/-- `k = 4`, left side. -/
theorem combine_k4_left (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = false)
    (hl : (c.l &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : c.k.toNat = 4)
    (skipall : ∀ j, j < 256 →
      front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
        (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
        (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f = true)
    (inc0 : ∀ j : Nat, j < 256 →
      (mixing (c.a ||| flag (next (c.l ||| c.r))) c.b &&& 255) == word j →
      front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
        (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
        (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f = true) :
    NodeOK c := by
  refine combine_left_univ c m hn endp high small hr hl ?_ skipall (by omega)
  intro j hj
  have hk4 : c.k = 4 := UInt64.toNat_inj.mp (by rw [hk]; rfl)
  rw [hk4]
  simp only [accepts_four]
  by_cases h : ((mixing (c.a ||| flag (next (c.l ||| c.r))) c.b &&& 255) == word j) = true
  · simp only [h, Bool.not_true, Bool.false_or]
    exact inc0 j hj h
  · simp only [h, Bool.not_false, Bool.true_or]

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-- `4 < k`, right side: one worker witnessing both parts suffices. -/
theorem combine_gt4_right (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : 4 < c.k.toNat) (j : Nat) (hj : j < 256)
    (h : ((!accepts (worker c.p j) c.k c.a (c.b ||| flag (next (c.l ||| c.r))) ||
        front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
          (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
          (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f) &&
       front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
         (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
         (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f) = true) :
    NodeOK c :=
  combine_right_exi c m hn endp high small hr hk j hj h

/-- `4 < k`, left side. -/
theorem combine_gt4_left (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : ¬ ((c.l ||| c.r == 0) = true))
    (high : ¬ ((c.f + estimate (bank c.p) c.l c.r < 2991) = true))
    (small : ¬ ((!small (next (c.l ||| c.r))) = true))
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = false)
    (hl : (c.l &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : 4 < c.k.toNat) (j : Nat) (hj : j < 256)
    (h : ((!accepts (worker c.p j) c.k (c.a ||| flag (next (c.l ||| c.r))) c.b ||
        front (worker c.p j) (incCtx c).n (incCtx c).l (incCtx c).r (incCtx c).a (incCtx c).b
          (incCtx c).c (incCtx c).e (incCtx c).u (incCtx c).v (incCtx c).evb (incCtx c).odb
          (incCtx c).lo (incCtx c).hi (incCtx c).k (incCtx c).f) &&
       front (worker c.p j) (skipCtx c).n (skipCtx c).l (skipCtx c).r (skipCtx c).a (skipCtx c).b
         (skipCtx c).c (skipCtx c).e (skipCtx c).u (skipCtx c).v (skipCtx c).evb (skipCtx c).odb
         (skipCtx c).lo (skipCtx c).hi (skipCtx c).k (skipCtx c).f) = true) :
    NodeOK c := by
  refine ready_of_witness hk j hj ?_
  have hline := front_node_left c j m hn
    (by simpa using endp) (by simpa using high) (by simpa using small) hr hl
  rw [hline]
  exact h

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-!
### The split tree

The certificate is a tree whose nodes are `Ctx` and whose leaves are closed
facts.  For the kernel check we do not need to materialise the tree as a
data structure here: the facts are provided by the checker, and the only
Lean content is that the facts compose.  The composition is exactly the
combine lemmas above.

At a node the guards determine the shape:

* terminal guard fires: `endFirst`/`false`/`endFirst` — the node is closed
  by a single closed Bool fact (`Ready` level, supplied by the checker);
* otherwise the node splits into `incCtx c` (counter `k+1`) and `skipCtx c`
  (counter `k`), and the branches are combined by `combine_*_univ` /
  `combine_*_exi` for `k ≤ 4` / `4 < k`.
-/

/-- Shape of a node of the search tree: a leaf closed by a checker-supplied
`Ready` fact, or an internal node split into include and skip branches. -/
inductive Shape where
  | leaf
  | node

/-- The shape of a node from the guard values. -/
def shapeOf (c : Ctx) : Shape :=
  let d := next (c.l ||| c.r)
  if (c.l ||| c.r == 0) = true then .leaf
  else if (c.f + estimate (bank c.p) c.l c.r < 2991) = true then .leaf
  else if (!small d) = true then .leaf
  else .node

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-- A checker-supplied fact at a node for a fixed axis `p`: every worker's
`front` value is `true`.  The axis is passed explicitly because the branch
states keep the parent's axis. -/
def AllTrue (p : Bool) (c : Ctx) : Prop :=
  ∀ j, j < 256 → front (worker p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f = true

/-- `AllTrue` implies `NodeOK` (it is the universal form of `Ready`). -/
theorem all_true_nodeOK (c : Ctx) (h : AllTrue c.p c) : NodeOK c := ready_of_all h

/-! The soundness induction for the tree:

`split_sound c` says: given, for every node in the subtree rooted at `c`,
the leaves' facts and the internal nodes' shape information, `NodeOK c`
holds.  We state the whole induction as a single recursive function over
`n = c.n` (the number of remaining inclusions), so the kernel sees only
the composition of the combine lemmas. -/

/-- At `k ≤ 4` with both branches' `AllTrue` facts, the node is `NodeOK`
(right side). -/
theorem node_of_children_le4_right (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : (c.l ||| c.r == 0) = false)
    (high : (c.f + estimate (bank c.p) c.l c.r < 2991) = false)
    (small : (!small (next (c.l ||| c.r))) = false)
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : c.k.toNat ≤ 4)
    (inc : AllTrue c.p (incCtx c)) (skip : AllTrue c.p (skipCtx c)) : NodeOK c := by
  have hk4 : c.k.toNat = 4 ∨ c.k.toNat < 4 := by omega
  rcases hk4 with h | h
  · refine combine_k4_right c m hn (by simp [endp]) (by simp [high]) (by simp [small]) hr h
      (fun j hj => skip j hj) (fun j hj _ => inc j hj)
  · refine combine_lt4_right c m hn (by simp [endp]) (by simp [high]) (by simp [small]) hr h
      (fun j hj => inc j hj) (fun j hj => skip j hj)

/-- Same, left side. -/
theorem node_of_children_le4_left (c : Ctx) (m : Nat) (hn : c.n = m + 1)
    (endp : (c.l ||| c.r == 0) = false)
    (high : (c.f + estimate (bank c.p) c.l c.r < 2991) = false)
    (small : (!small (next (c.l ||| c.r))) = false)
    (hr : (c.r &&& flag (next (c.l ||| c.r)) != 0) = false)
    (hl : (c.l &&& flag (next (c.l ||| c.r)) != 0) = true)
    (hk : c.k.toNat ≤ 4)
    (inc : AllTrue c.p (incCtx c)) (skip : AllTrue c.p (skipCtx c)) : NodeOK c := by
  have hk4 : c.k.toNat = 4 ∨ c.k.toNat < 4 := by omega
  rcases hk4 with h | h
  · refine combine_k4_left c m hn (by simp [endp]) (by simp [high]) (by simp [small]) hr hl h
      (fun j hj => skip j hj) (fun j hj _ => inc j hj)
  · refine combine_lt4_left c m hn (by simp [endp]) (by simp [high]) (by simp [small]) hr hl h
      (fun j hj => inc j hj) (fun j hj => skip j hj)

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-!
### The certificate tree, formally

The tree is a Lean inductive type with three constructors matching the
node regimes.  `Cert c` means: the node `c` is `NodeOK`, as witnessed by
this tree.  `Cert.sound` is the composition of the combine lemmas.
-/

/-- A node's `front` fact for one specific worker and axis. -/
def Fact (p : Bool) (c : Ctx) (j : Nat) : Prop :=
  front (worker p j) c.n c.l c.r c.a c.b c.c c.e c.u c.v c.evb c.odb c.lo c.hi c.k c.f = true

/-- The certificate tree. -/
inductive Cert : Ctx → Prop where
  | leaf : ∀ c, AllTrue c.p c → Cert c
  | node : ∀ c (m : Nat), c.n = m + 1 →
      (c.l ||| c.r == 0) = false →
      (c.f + estimate (bank c.p) c.l c.r < 2991) = false →
      (!small (next (c.l ||| c.r))) = false →
      (c.r &&& flag (next (c.l ||| c.r)) != 0) = true → c.k.toNat < 4 →
      Cert (incCtx c) → Cert (skipCtx c) → Cert c
  | node4 : ∀ c (m : Nat), c.n = m + 1 →
      (c.l ||| c.r == 0) = false →
      (c.f + estimate (bank c.p) c.l c.r < 2991) = false →
      (!small (next (c.l ||| c.r))) = false →
      (c.r &&& flag (next (c.l ||| c.r)) != 0) = true → c.k.toNat = 4 →
      (∀ j : Nat, j < 256 → (mixing c.a (c.b ||| flag (next (c.l ||| c.r))) &&& 255) == word j → Fact c.p (incCtx c) j) →
      AllTrue c.p (skipCtx c) → Cert c
  | nodeL : ∀ c (m : Nat), c.n = m + 1 →
      (c.l ||| c.r == 0) = false →
      (c.f + estimate (bank c.p) c.l c.r < 2991) = false →
      (!small (next (c.l ||| c.r))) = false →
      (c.r &&& flag (next (c.l ||| c.r)) != 0) = false →
      (c.l &&& flag (next (c.l ||| c.r)) != 0) = true → c.k.toNat < 4 →
      Cert (incCtx c) → Cert (skipCtx c) → Cert c
  | node4L : ∀ c (m : Nat), c.n = m + 1 →
      (c.l ||| c.r == 0) = false →
      (c.f + estimate (bank c.p) c.l c.r < 2991) = false →
      (!small (next (c.l ||| c.r))) = false →
      (c.r &&& flag (next (c.l ||| c.r)) != 0) = false →
      (c.l &&& flag (next (c.l ||| c.r)) != 0) = true → c.k.toNat = 4 →
      (∀ j : Nat, j < 256 → (mixing (c.a ||| flag (next (c.l ||| c.r))) c.b &&& 255) == word j → Fact c.p (incCtx c) j) →
      AllTrue c.p (skipCtx c) → Cert c

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)


/-- `incCtx` raises the counter by one. -/
theorem incCtx_k (c : Ctx) : (incCtx c).k = c.k + 1 := by
  unfold incCtx
  dsimp only
  split <;> rfl

/-- `skipCtx` keeps the counter. -/
theorem skipCtx_k (c : Ctx) : (skipCtx c).k = c.k := by
  unfold skipCtx
  dsimp only
  split <;> rfl

/-- `incCtx` keeps the axis. -/
theorem incCtx_p (c : Ctx) : (incCtx c).p = c.p := by
  unfold incCtx
  dsimp only
  split <;> rfl

/-- `skipCtx` keeps the axis. -/
theorem skipCtx_p (c : Ctx) : (skipCtx c).p = c.p := by
  unfold skipCtx
  dsimp only
  split <;> rfl

/-- `k < 4` node: the include child is universal. -/
theorem cert_inc_univ (c : Ctx) (hk : c.k.toNat < 4) (h : NodeOK (incCtx c)) :
    AllTrue c.p (incCtx c) := by
  intro j hj
  unfold NodeOK at h
  rw [incCtx_p] at h
  rcases h with all | ⟨gt, _⟩
  · exact all j hj
  · rw [incCtx_k] at gt
    have hnk : (c.k + 1).toNat = c.k.toNat + 1 := by
      rw [UInt64.toNat_add]
      have : c.k.toNat + 1 < 2^64 := by omega
      exact Nat.mod_eq_of_lt this
    rw [hnk] at gt
    omega

/-- `AllTrue` implies `NodeOK` in the universal regime. -/
theorem sound_leaf (c : Ctx) (h : AllTrue c.p c) : NodeOK c := ready_of_all h

/-- `k < 4` node: the skip child is universal. -/
theorem cert_skip_univ (c : Ctx) (hk : c.k.toNat < 4) (h : NodeOK (skipCtx c)) :
    AllTrue c.p (skipCtx c) := by
  intro j hj
  unfold NodeOK at h
  rw [skipCtx_p] at h
  rcases h with all | ⟨gt, _⟩
  · exact all j hj
  · rw [skipCtx_k] at gt
    omega

/-- `Cert → NodeOK`, by structural induction on the certificate. -/
theorem Cert.sound : ∀ c, Cert c → NodeOK c
  | c, .leaf _ h => sound_leaf c h
  | c, .node _ m hn endp high small hr hk inc skip => by
      exact node_of_children_le4_right c m hn endp high small hr (by omega)
        (cert_inc_univ c hk (Cert.sound _ inc)) (cert_skip_univ c hk (Cert.sound _ skip))
  | c, .node4 _ m hn endp high small hr hk inc0 skipall => by
      exact combine_k4_right c m hn (by simp [endp]) (by simp [high]) (by simp [small]) hr hk
        (fun j hj => skipall j hj) (fun j hj hc => inc0 j hj hc)
  | c, .nodeL _ m hn endp high small hr hl hk inc skip => by
      exact node_of_children_le4_left c m hn endp high small hr hl (by omega)
        (cert_inc_univ c hk (Cert.sound _ inc)) (cert_skip_univ c hk (Cert.sound _ skip))
  | c, .node4L _ m hn endp high small hr hl hk inc0 skipall => by
      exact combine_k4_left c m hn (by simp [endp]) (by simp [high]) (by simp [small]) hr hl hk
        (fun j hj => skipall j hj) (fun j hj hc => inc0 j hj hc)

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-- From certificates at the two root states one gets `Engine.complete`. -/
theorem complete_of_certs
    (h0 : Cert (rootCtx false)) (h1 : Cert (rootCtx true)) :
    complete := by
  exact complete_of_roots (Cert.sound _ h0) (Cert.sound _ h1)

end MathProof.W53.Engine

namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

/-- Certificates at the two roots give the standard-axiom conditional
theorem of `W53Coverage`. -/
theorem certification_of_certs
    (h0 : Cert (rootCtx false)) (h1 : Cert (rootCtx true)) :
    Mask.covers Small.values 5980 Small.masks ∧
    Census.atLeast Small.values 5980 728 ∧ Census.atMost Small.values 5980 728 ∧
    (¬ Census.atLeast Small.values 5980 729) ∧ (∀ n : Nat, feasible n ↔ n < 171) :=
  certification (complete_of_certs h0 h1)

end MathProof.W53.Engine
