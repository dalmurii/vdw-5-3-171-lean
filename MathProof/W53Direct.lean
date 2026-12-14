module
public import MathProof.W53Compact
import all MathProof.W53Compact
import all MathProof.W53Census
import all MathProof.W53Mask
import all MathProof.W53

/-!
# Counting both directions without reflection

The search emits a set in every pass for which the first parity reaches
2991. We need only an upper bound on the total number of such incidences.
A set can contribute two rows. No symmetry or disjointness of the passes
is assumed. The bound on the total remains an external computation.
-/

public section
namespace MathProof.W53.Direct
open Census Mask Small

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000

/-- Bit zero is integer 1. Thus r = 0 tests the odd integers. -/
def qualifies (r x : Nat) : Bool :=
  decide (2991 ≤ amount (fun i => x.testBit i && decide (i%2 = r)) 0 values)

def tally (xs : List Nat) : Nat × Nat :=
  ((xs.filter (qualifies 0)).length, (xs.filter (qualifies 1)).length)

def ceiling : Prop := ∀ xs, family values cap xs → (tally xs).1 + (tally xs).2 ≤ 738

private theorem partition (x j : Nat) (v : List Nat) :
    amount x.testBit j v =
      amount (fun i => x.testBit i && decide (i%2 = 0)) j v +
      amount (fun i => x.testBit i && decide (i%2 = 1)) j v := by
  induction v generalizing j with
  | nil => rfl
  | cons u us ih =>
    simp only [amount, ih (j+1), Bool.and_eq_true, decide_eq_true_eq]
    have : j%2 = 0 ∨ j%2 = 1 := by omega
    grind

theorem counted {x : Nat} (h : eligible values cap x) :
    qualifies 0 x = true ∨ qualifies 1 x = true := by
  obtain ⟨s, _, heavy, rep⟩ := h
  have pts := mask_score values (by decide +kernel) rep
  have strong : 5980 < amount x.testBit 0 values := by
    change cap < (tariff values x).2
    rw [pts]
    exact heavy
  rw [partition] at strong
  simp only [qualifies, decide_eq_true_eq]
  omega

theorem combine {xs ys : List Nat} {a b c d : Nat}
    (one : tally xs = (a, b)) (two : tally ys = (c, d)) :
    tally (xs ++ ys) = (a+c,b+d) := by
  simp only [tally, List.filter_append, List.length_append, Prod.mk.injEq] at *
  exact ⟨by rw [one.1,two.1], by rw [one.2,two.2]⟩

private theorem chunk0 : tally part0 = (28,38) := by decide +kernel
private theorem chunk1 : tally part1 = (25,41) := by decide +kernel
private theorem chunk2 : tally part2 = (27,37) := by decide +kernel
private theorem chunk3 : tally part3 = (32,32) := by decide +kernel
private theorem chunk4 : tally part4 = (34,32) := by decide +kernel
private theorem chunk5 : tally part5 = (38,28) := by decide +kernel
private theorem chunk6 : tally part6 = (22,42) := by decide +kernel
private theorem chunk7 : tally part7 = (50,14) := by decide +kernel
private theorem chunk8 : tally part8 = (37,28) := by decide +kernel
private theorem chunk9 : tally part9 = (23,41) := by decide +kernel
private theorem chunk10 : tally part10 = (18,46) := by decide +kernel
private theorem chunk11 : tally part11 = (12,13) := by decide +kernel

theorem stored : tally masks = (346,392) := by
  unfold masks
  exact combine chunk0 (combine chunk1 (combine chunk2 (combine chunk3 (combine chunk4 (combine chunk5 (combine chunk6 (combine chunk7 (combine chunk8 (combine chunk9 (combine chunk10 (chunk11)))))))))))

def shared (x : Nat) : Bool := qualifies 0 x && qualifies 1 x

theorem sum_count {xs : List Nat} (h : family values cap xs) :
    (tally xs).1 + (tally xs).2 = xs.length + (xs.filter shared).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have c := counted (h.2 x List.mem_cons_self)
    have rest := ih ⟨(List.nodup_cons.mp h.1).2,
      fun m hm => h.2 m (List.mem_cons_of_mem x hm)⟩
    unfold tally at rest
    cases a : qualifies 0 x <;> cases b : qualifies 1 x <;>
      simp [tally, shared, a, b] at c ⊢ <;> omega

private theorem common {xs : List Nat} (h : family values cap xs)
    (n : xs.length = 728) (t : tally xs = (346,392)) :
    (xs.filter shared).length = 10 := by
  have equal := sum_count h
  rw [n, t] at equal
  omega

theorem overlap : (masks.filter shared).length = 10 :=
  common (checked_family inspect_ok) size stored

theorem from_total (h : ceiling) : atMost values cap count := by
  have cert := checked_family inspect_ok
  have present' (x : Nat) (good : eligible values cap x) : x ∈ masks := by
    apply Decidable.byContradiction
    intro missing
    have too := h (x :: masks) ⟨List.nodup_cons.mpr ⟨missing,cert.1⟩,
      fun y hy => (List.mem_cons.mp hy).elim (fun e => e.symm ▸ good) (cert.2 y)⟩
    have hit := counted good
    have data := stored
    simp only [tally, Prod.mk.injEq] at data
    simp only [tally, List.filter_cons] at too
    split at too <;> split at too <;> grind [List.length_cons]
  rw [← size]
  intro xs hx
  apply hx.1.length_le_of_subset
  intro x hm
  exact present' x (hx.2 x hm)

theorem to_total (h : atMost values cap count) : ceiling := by
  rw [← size] at h
  have cert := checked_family inspect_ok
  intro xs hx
  have subset (r : Nat) : xs.filter (qualifies r) ⊆ masks.filter (qualifies r) := by
    intro x xmem
    obtain ⟨xmem, pr⟩ := List.mem_filter.mp xmem
    exact List.mem_filter.mpr ⟨present cert h (hx.2 x xmem),pr⟩
  have low := List.Nodup.length_le_of_subset (hx.1.filter (qualifies 0)) (subset 0)
  have high := List.Nodup.length_le_of_subset (hx.1.filter (qualifies 1)) (subset 1)
  have two := stored
  simp only [tally, Prod.mk.injEq] at two
  unfold tally
  omega

theorem certification :
    family values cap masks ∧ masks.length = 728 ∧ tally masks = (346,392) ∧
    (masks.filter shared).length = 10 ∧
    (ceiling ↔ atMost values cap count) ∧
    (ceiling → ∀ n : Nat, feasible n ↔ n < 171) :=
  ⟨checked_family inspect_ok, size, stored, overlap, ⟨from_total, to_total⟩,
   fun upper => by_count.2 (from_total upper)⟩

end MathProof.W53.Direct
