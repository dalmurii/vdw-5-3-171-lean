import Eliminate

namespace K53
open MathProof.W53 W53Bridge
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000

def one (i : Nat) := Nat.shiftLeft 1 i
theorem one_iff {i j : Nat} : (one i).testBit j = true ↔ i = j := by
  change (1 <<< i).testBit j = true ↔ _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow,decide_eq_true_eq]
theorem singleBit {x i : Nat} : bits (one i) x ↔ x.testBit i = true :=
  ⟨fun h => h _ (one_iff.mpr rfl),fun h _j e => (one_iff.mp e) ▸ h⟩
theorem minus {x a : Nat} (ha : bits x a) {i : Nat} (h : x.testBit i = false) :
    bits x (diff a (one i)) := by
  intro j e
  apply diff_iff.mpr
  refine ⟨ha j e, Bool.eq_false_iff.mpr fun hij => ?_⟩
  exact Bool.false_ne_true (h.symm.trans ((one_iff.mp hij).symm ▸ e))
theorem subjoin {a b x : Nat} (l : bits a x) (r : bits b x) :
    bits (a ||| b) x := fun i h => (join_iff.mp h).elim (l i) (r i)
theorem submeet {a b x : Nat} (l : bits x a) (r : bits x b) :
    bits x (a &&& b) := fun i h => meet_iff.mpr ⟨l i h,r i h⟩
theorem without {a b : Nat} : bits (diff a b) a :=
  fun _ h => (diff_iff.mp h).1

def low (u : Nat) := Nat.ble (points u) 5980
def inside (x : Nat) := Small.masks.any (Nat.beq x)

def decided (r h : Nat) (fallback : Bool) :=
  if low h then true else if !(Nat.beq (r &&& h) r) then true
  else if Nat.beq h r then inside r else fallback

theorem descend {x r h : Nat} {y : Bool} (hx : Candidate x) (lo : bits r x)
    (bound : bits x h) (ok : decided r h y = true) : y = true := by
  have heavy : low h = false := by
    apply Bool.eq_false_iff.mpr
    rw [low, Ne, Nat.ble_eq]
    exact Nat.not_le_of_gt (Nat.lt_of_lt_of_le hx.heavy (score_mono bound))
  have link := bits_iff.mp (bits_trans lo bound)
  simp only [decided, heavy,link,Nat.beq_eq,Bool.not_eq_true', Bool.false_eq_true,↓reduceIte] at ok
  have z : r.beq r ≠ false := by rw [show Nat.beq r r = true by rw [Nat.beq_eq]]; decide
  rw [ite_eq_right z] at ok
  split at ok
  · next he =>
    rw [he] at bound
    obtain ⟨v,hv,eq⟩ := List.any_eq_true.mp ok
    rw [Nat.beq_eq] at eq
    exact False.elim (hx.missed ((eq.symm.trans (bits_eq lo bound)) ▸ hv))
  · exact ok

def checkBox : Nat → Nat → Nat → Bool
  | 0, r, u => decided r (possible r &&& u) false
  | d+1, r, u =>
    let h := possible r &&& u
    let b := one (Nat.log2 (diff h r))
    decided r h (checkBox d (r ||| b) h && checkBox d r (diff h b))

theorem box_ok {x : Nat} (hx : Candidate x) (d r u : Nat)
    (lo : bits r x) (hi : bits x u) (ok : checkBox d r u = true) : False := by
  induction d generalizing r u with
  | zero =>
    rw [checkBox] at ok
    exact Bool.false_ne_true (descend hx lo (submeet (upper hx lo) hi) ok)
  | succ d ih =>
    rw [checkBox] at ok
    have h := submeet (upper hx lo) hi
    obtain ⟨yes,no⟩ := (Bool.and_eq_true _ _).mp (descend hx lo h ok)
    cases eq : x.testBit (Nat.log2 (diff (possible r &&& u) r)) with
    | false => exact ih _ _ lo (minus h eq) no
    | true => exact ih _ _ (subjoin lo (singleBit.mpr eq)) h yes

def testOne (r : Nat) :=
  checkBox 2 r arena &&
  (List.range 171).all fun i =>
    !r.testBit i || checkBox 2 (diff r (one i)) (diff arena (one i))

def near (r x : Nat) : Prop := bits r x ∨ ∃ i, r.testBit i = true ∧ bits (diff r (one i)) x

theorem row_closed {r : Nat} (inRange : bits r arena) (ok : testOne r = true) : region (near r) := by
  intro x hx sub
  obtain ⟨all,part⟩ := (Bool.and_eq_true _ _).mp ok
  rcases sub with full | ⟨i,mem,hlo⟩
  · exact box_ok hx _ _ _ full hx.fits all
  · cases e : x.testBit i with
    | true =>
      have b : bits r x := by
        intro j hj
        by_cases h : i = j
        · exact h ▸ e
        exact hlo j (diff_iff.mpr ⟨hj,Bool.eq_false_iff.mpr (fun u => h (one_iff.mp u))⟩)
      exact box_ok hx _ _ _ b hx.fits all
    | false =>
      have good : i < 171 := mem_u.mp (inRange i mem)
      have h := List.all_eq_true.mp part i (List.mem_range.mpr good)
      simp only [mem,Bool.not_true,Bool.false_or] at h
      exact box_ok hx _ _ _ hlo (minus hx.fits e) h

end K53
