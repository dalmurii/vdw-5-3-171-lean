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
