import Box
namespace K53
open MathProof.W53 W53Bridge

theorem joinTests {l r : List Nat} (a : l.all testOne = true) (b : r.all testOne = true) :
    (l ++ r).all testOne = true := by rw [List.all_append, a,b]; rfl

theorem listedFits {r : Nat} (inList : r ∈ Small.masks) : bits r arena := by
  intro i hi
  exact mem_u.mpr (((Census.decode_spec (mask_range _ inList) i).mp hi).1)

theorem allRows (done : Small.masks.all testOne = true) {x r : Nat} (hx : Candidate x)
    (hr : r ∈ Small.masks) : ¬ near r x :=
  row_closed (listedFits hr) (List.all_eq_true.mp done r hr) x hx

end K53
