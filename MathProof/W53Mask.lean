module
public import MathProof.W53Pricing
import all MathProof.W53
import all MathProof.W53Packing
import all MathProof.W53Pricing

/-!
# A certificate using only a list of masks

Position i+1 is bit i. All scores are recomputed from a common vector.
The sole coverage premise states inclusion of every progression-free
set above the supplied cap. A second lemma permits a rescaling of the
original weights by an exactly checked rational bound.
-/

public section
namespace MathProof.W53.Mask

def amount (f : Nat → Bool) : Nat → List Nat → Nat
  | _, [] => 0
  | j, v :: vs => (if f j then v else 0) + amount f (j+1) vs

def mass (v : List Nat) (s : Sites) := amount (fun j => s (j+1)) 0 v

def representsMask (s : Sites) (x : Nat) : Prop :=
  ∀ i : Nat, x.testBit i = true ↔ i < 171 ∧ s (i+1) = true

def covers (v : List Nat) (cap : Nat) (masks : List Nat) : Prop :=
  ∀ s, freeSet s → cap < mass v s → ∃ x ∈ masks, representsMask s x

def tariff (v : List Nat) (x : Nat) : Item := (x, amount x.testBit 0 v)

def check (v : List Nat) (cap : Nat) (masks : List Nat) : Bool :=
  decide (v.length = 171) && pairBound cap v.sum (masks.map (tariff v))

theorem mask_score (v : List Nat) (length : v.length = 171) {s : Sites} {x : Nat}
    (h : representsMask s x) : (tariff v x).2 = mass v s := by
  have aux (w : List Nat) (j : Nat) (hw : j + w.length ≤ 171) :
      amount x.testBit j w = amount (fun i => s (i+1)) j w := by
    induction w generalizing j with
    | nil => rfl
    | cons a w ih =>
      rw [List.length_cons] at hw
      have site := (h j).trans (and_iff_right (show j < 171 by omega))
      simp only [amount, site, ih (j+1) (by omega)]
  exact aux v 0 (by omega)

theorem no_overlap {s t : Sites} {x y : Nat} (hx : representsMask s x)
    (hy : representsMask t y) (dis : apart s t) : x &&& y = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  apply Bool.eq_false_iff.mpr
  intro both
  have h := (Bool.and_eq_true _ _).mp both
  obtain ⟨hi, left⟩ := (hx i).mp h.1
  exact Bool.eq_false_iff.mp (dis (i+1) (Nat.zero_lt_succ _) hi left) ((hy i).mp h.2).2

theorem add_up (c : Nat → Fin 5) (v : List Nat) (j : Nat) :
    sum5 (fun k => amount (fun i => fiber c k (i+1)) j v) = v.sum := by
  induction v generalizing j with
  | nil => rfl
  | cons u us ih =>
    specialize ih (j+1)
    simp only [List.sum_cons, sum5, amount, fiber, beq_iff_eq] at *
    grind

theorem impossible (v : List Nat) (cap : Nat) (masks : List Nat)
    (full : covers v cap masks) (pass : check v cap masks = true) :
    ¬ feasible 171 := by
  rintro ⟨c,hc⟩
  obtain ⟨l, test⟩ := (Bool.and_eq_true _ _).mp pass
  have length := of_decide_eq_true l
  obtain ⟨i,j,hij,order,need⟩ := two_largest (fun i => mass v (fiber c i))
  have sum : sum5 (fun i => mass v (fiber c i)) = v.sum := add_up c v 0
  rw [sum] at need
  unfold pairBound at test
  obtain ⟨low, checks⟩ := (Bool.and_eq_true _ _).mp test
  have small := of_decide_eq_true low
  obtain ⟨x, hx, xs⟩ := full _ (class_free hc i) (by omega)
  have xp := mask_score v length xs
  have xm := List.mem_map_of_mem (f := tariff v) hx
  obtain ⟨top,px⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp checks _ xm)
  have upper := of_decide_eq_true top
  obtain ⟨y, hy, ys⟩ := full _ (class_free hc j) (by omega)
  have yp := mask_score v length ys
  have ym := List.mem_map_of_mem (f := tariff v) hy
  have scan := ((Bool.or_eq_true _ _).mp px).resolve_left fun p => by
    have := of_decide_eq_true p
    omega
  have pair := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp scan _ ym)
  have both := of_decide_eq_true (pair.resolve_left fun p =>
    of_decide_eq_true p (no_overlap xs ys (distinct hij)))
  omega

theorem classification (v : List Nat) (cap : Nat) (masks : List Nat)
    (full : covers v cap masks) (pass : check v cap masks = true) (n : Nat) :
    feasible n ↔ n < 171 := by
  have restrict {i j : Nat} (h : feasible j) (le : i ≤ j) : feasible i :=
    h.elim fun c hc => ⟨c, fun a d ha hd last => hc a d ha hd (Nat.le_trans last le)⟩
  exact ⟨fun h => Nat.lt_of_not_ge fun ge => impossible v cap masks full pass (restrict h ge),
         fun h => restrict at_least_170 (Nat.le_of_lt_succ h)⟩

theorem original (s : Sites) : mass weights s = score s := by
  have len : weights.length = 171 := by decide +kernel
  have aux (n : Nat) (hn : n ≤ weights.length) :
      mass weights s = subtotal s n + amount (fun i => s (i+1)) n (weights.drop n) := by
    induction n with
    | zero => simp [mass, subtotal]
    | succ n ih =>
      specialize ih (Nat.le_of_succ_le hn)
      rw [List.drop_eq_getElem_cons (show n < weights.length from hn), amount] at ih
      have equal : weight (n+1) = weights[n] := by
        simp [weight, List.getElem?_eq_getElem (show n < weights.length from hn)]
      rw [subtotal, equal, Nat.add_assoc]
      exact ih
  simpa only [score, List.drop_eq_nil_of_le (Nat.le_of_eq len), amount, Nat.add_zero] using
    aux 171 (Nat.le_of_eq len.symm)

/-- Sum of the positive parts of b*vᵢ - a*wᵢ (natural subtraction). -/
def errorSum (a b : Nat) : List Nat → List Nat → Nat
  | p :: ps, q :: qs => (b*p - a*q) + errorSum a b ps qs
  | _, _ => 0

theorem rescale (a b : Nat) (v w : List Nat) (len : v.length = w.length)
    (s : Sites) : b*mass v s ≤ a*mass w s + errorSum a b v w := by
  have aux (j : Nat) (p q : List Nat) (h : p.length = q.length) :
      b*amount (fun i => s (i+1)) j p ≤
        a*amount (fun i => s (i+1)) j q + errorSum a b p q := by
    induction p generalizing j q with
    | nil => simp [amount]
    | cons u us ih =>
      cases q with
      | nil => simp at h
      | cons t ts =>
        specialize ih (j+1) ts (by simpa using h)
        simp only [amount, Nat.mul_add, errorSum]
        split
        · omega
        · simp only [Nat.mul_zero]
          omega
  exact aux 0 v w len

/-- Rational comparison on the unlisted sets, without floating-point arithmetic. -/
def compare (v : List Nat) (cap a b : Nat) : Bool :=
  decide (v.length = 171 ∧ a*33999 + errorSum a b v weights < b*(cap+1))

theorem transfer (v : List Nat) (cap a b : Nat) (masks : List Nat)
    (cert : compare v cap a b = true)
    (old : covers weights 33999 masks) : covers v cap masks := by
  intro s hs large
  obtain ⟨len,h⟩ := of_decide_eq_true cert
  apply old s hs
  have new := Nat.mul_le_mul_left b (show cap+1 ≤ mass v s from large)
  have wlen : weights.length = 171 := by decide +kernel
  have cost := rescale a b v weights (len.trans wlen.symm) s
  apply Nat.lt_of_not_ge
  intro small
  have lim := Nat.mul_le_mul_left a small
  omega

theorem via_original (v : List Nat) (cap a b : Nat) (l : List Item)
    (cert : compare v cap a b = true) (old : complete l) :
    covers v cap (l.map Prod.fst) := by
  apply transfer v cap a b _ cert
  intro s hs h
  rw [original] at h
  obtain ⟨x, hx, rep⟩ := old s hs h
  exact ⟨x.1, List.mem_map_of_mem hx, rep.2⟩

end MathProof.W53.Mask
