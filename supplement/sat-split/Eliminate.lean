import Domain

namespace K53
open MathProof.W53 Mask W53Bridge Std.Sat
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def diff (x y : Nat) : Nat := x ^^^ (x &&& y)
theorem diff_iff {x y i : Nat} : (diff x y).testBit i = true ↔
    x.testBit i = true ∧ y.testBit i = false := by
  simp only [diff,Nat.testBit_xor,Nat.testBit_and]
  cases x.testBit i <;> cases y.testBit i <;> decide
theorem join_iff {x y i : Nat} : (x ||| y).testBit i = true ↔
    x.testBit i = true ∨ y.testBit i = true := by rw [Nat.testBit_or, Bool.or_eq_true]
theorem meet_iff {x y i : Nat} : (x &&& y).testBit i = true ↔
    x.testBit i = true ∧ y.testBit i = true := by rw [Nat.testBit_and,Bool.and_eq_true]

def blocked (r d : Nat) :=
  let p := r &&& (r >>> d)
  (p >>> d) ||| (p <<< (2*d)) ||| ((r &&& (r >>> (2*d))) <<< d)

def ban (r : Nat) : Nat → Nat
  | 0 => 0
  | d+1 => ban r d ||| blocked r (d+1)
def possible (r : Nat) := diff arena (ban r 85)

theorem cannot_choose {x r i d : Nat} (hx : plain x) (hr : bits r x)
    (hi : x.testBit i = true) (hd : 0 < d) : (blocked r d).testBit i = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  simp only [blocked,Nat.testBit_or,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hit
  rcases hit with ((⟨u,v⟩|⟨h,u,v⟩)|⟨h,u,v⟩)
  · apply hx i d hd hi
    · rw [Nat.add_comm];exact hr _ u
    · rw [show i+2*d = d+(d+i) by omega]; exact hr _ v
  · refine hx (i-2*d) d hd (hr _ u) ?_ ?_
    · rw [Nat.add_comm];exact hr _ v
    · rwa [Nat.sub_add_cancel h]
  · refine hx (i-d) d hd (hr _ u) ?_ ?_
    · rwa [Nat.sub_add_cancel h]
    · rw [Nat.add_comm];exact hr _ v

theorem avoid_ban {x r i : Nat} (hx : plain x) (hr : bits r x) (hi : x.testBit i = true)
    (j : Nat) : (ban r j).testBit i = false := by
  induction j with
  | zero => simp [ban]
  | succ j ih =>
    rw [ban, Nat.testBit_or,ih,cannot_choose hx hr hi (Nat.zero_lt_succ j)]
    rfl

theorem upper {x r : Nat} (hx : Candidate x) (hr : bits r x) :
    bits x (possible r) := fun i hi =>
  diff_iff.mpr ⟨hx.fits i hi,avoid_ban hx.clear hr hi 85⟩

theorem close (r : Nat) (small : points (possible r) ≤ 5980) :
    region (bits r) :=
  fun _ hx hr => (Nat.not_le_of_gt hx.heavy) (Nat.le_trans (score_mono (upper hx hr)) small)

def first : Nat := 0x40800422101220001848600000000000000
theorem first_score : points (possible first) = 5514 := by decide +kernel
theorem first_closed : region (bits first) :=
  close _ (by rw [first_score]; decide)
theorem first_remainder (rest : region fun x => ¬ bits first x) : query.Unsat :=
  refute _ first_closed rest

#print axioms K53.first_closed
#print axioms K53.first_remainder
end K53
