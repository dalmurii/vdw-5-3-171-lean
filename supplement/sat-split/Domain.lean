import Split

namespace K53
open MathProof.W53 Mask W53Bridge Std.Sat
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000

def width : Nat := 171
def arena : Nat := 2^171 - 1
def points (x : Nat) := amount x.testBit 0 Small.values
def bits (x y : Nat) : Prop := ∀ i : Nat, x.testBit i = true → y.testBit i = true
def plain (x : Nat) : Prop :=
  ∀ i d : Nat, 0 < d → x.testBit i = true → x.testBit (i+d) = true →
     x.testBit (i+2*d) = true → False

structure Candidate (x : Nat) : Prop where
  fits : bits x arena
  clear : plain x
  heavy : 5980 < points x
  missed : x ∉ Small.masks

theorem bits_refl (x : Nat) : bits x x := fun _ h => h
theorem bits_trans {x y z : Nat} (a : bits x y) (b : bits y z) : bits x z :=
  fun i v => b i (a i v)
theorem bits_eq {x y : Nat} (a : bits x y) (b : bits y x) : x = y :=
  Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ⟨a i,b i⟩
theorem bits_iff {x y : Nat} : bits x y ↔ x &&& y = x := by
  constructor
  · intro h
    exact Nat.eq_of_testBit_eq fun i => by simp [Nat.testBit_and]; exact h i
  · intro h i hx
    have t := congrArg (fun a : Nat => a.testBit i) h
    simpa [Nat.testBit_and,hx] using t
theorem empty_bits (x : Nat) : bits 0 x := by simp [bits]
theorem mem_u {i : Nat} : arena.testBit i = true ↔ i < 171 := by
  unfold arena
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
theorem amount_le {x y : Nat} (h : bits x y) (w : List Nat) (i : Nat) :
    amount x.testBit i w ≤ amount y.testBit i w := by
  induction w generalizing i with
  | nil => simp [amount]
  | cons v vs ih =>
    simp only [amount]
    apply Nat.add_le_add _ (ih (i+1))
    by_cases b : x.testBit i = true
    · simp [b, h i b]
    · simp [b]
theorem score_mono {x y : Nat} (h : bits x y) : points x ≤ points y := amount_le h _ _

def extract (f : Nat → Bool) : Nat := Census.encode (unpack (fun v => f (varId v))) 171
theorem extract_bit (f : Nat → Bool) (i : Nat) :
    (extract f).testBit i = true ↔ i < 171 ∧ f (40*i) = true := by
  simp only [extract,Census.encode_spec,unpack, Nat.add_sub_cancel,varId]

theorem candidate_of_sat {f : Nat → Bool} (h : query.eval f = true) :
    Candidate (extract f) := by
  let a := fun v => f (varId v)
  let s := unpack a
  have hc : Holds a (rows Small.masks) := (eval_toCNF_iff _ _).mp h
  obtain ⟨front,weight⟩ := holds_append.mp hc
  obtain ⟨t,e⟩ := holds_append.mp front
  have hs : Agrees a s := unpack_ok _
  have fs := free_of_triples hs t
  have miss := missing_of_exclude hs e
  have high := high_of_scores weight hs
  have rep : representsMask s (extract f) := Census.encode_spec s 171
  refine ⟨fun i hi => mem_u.mpr ((rep i).mp hi).1, ?_, ?_, fun hm => miss ⟨_,hm,rep⟩⟩
  · intro i d hd h₁ h₂ h₃
    have hit := ((rep i).mp h₁).2
    have mid := ((rep _).mp h₂).2
    obtain ⟨last,fin⟩ := (rep _).mp h₃
    rw [Nat.add_right_comm i d 1] at mid
    rw [Nat.add_right_comm i (2*d) 1] at fin
    exact Bool.false_ne_true ((fs (i+1) d (by omega) hd (by omega) hit mid).symm.trans fin)
  · have eq : points (extract f) = mass Small.values s := mask_score Small.values
      (by decide +kernel) rep
    exact eq.symm ▸ high

def region (p : Nat → Prop) : Prop := ∀ x, Candidate x → p x → False

theorem refute (p : Nat → Prop) (hyes : region p) (hno : region (fun x => ¬ p x)) :
    query.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hit
  have cx := candidate_of_sat hit
  exact hno _ cx (hyes _ cx)

theorem conclude (hu : query.Unsat) :
    Census.atMost Small.values 5980 728 ∧ (¬ Census.atLeast Small.values 5980 729) ∧
    (∀ n : Nat, VanDerWaerden.P n ↔ 171 ≤ n) :=
  ⟨upper_of_unsat hu, no729_of_unsat hu, threshold_of_unsat hu⟩

#print axioms K53.candidate_of_sat
#print axioms K53.conclude
end K53
