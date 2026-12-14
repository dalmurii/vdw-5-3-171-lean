module
public import MathProof.W53Mask
import all MathProof.W53Mask
import all MathProof.W53

/-!
# The external premise can be just a count

All natural-number masks are interpreted from bit 0 (site 1) to bit 170
(site 171). The list is tested for strict order, input range, absence of
three-term progressions, and score. If the number of qualifying sets is at
most the length of this certified list, then it is complete.
-/

public section
namespace MathProof.W53.Census
open Mask

def eligible (v : List Nat) (cap x : Nat) : Prop :=
  ∃ s, freeSet s ∧ cap < mass v s ∧ representsMask s x

def family (v : List Nat) (cap : Nat) (xs : List Nat) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, eligible v cap x

def atMost (v : List Nat) (cap k : Nat) : Prop :=
  ∀ xs, family v cap xs → xs.length ≤ k

def atLeast (v : List Nat) (cap k : Nat) : Prop :=
  ∃ xs, family v cap xs ∧ xs.length = k

def encode (s : Sites) : Nat → Nat
  | 0 => 0
  | k+1 => encode s k ||| (if s (k+1) then 2^k else 0)

def decode (x : Nat) : Sites := fun k => x.testBit (k-1)

def noTriples (x : Nat) : Bool :=
  (List.range 85).all fun j =>
    decide ((x &&& (x >>> (j+1)) &&& (x >>> (2*(j+1)))) = 0)

def row (v : List Nat) (cap x : Nat) : Bool :=
  decide (x < 2^171) && noTriples x && decide (cap < (tariff v x).2)

def increasing : Nat → List Nat → Bool
  | _, [] => true
  | a, x :: xs => decide (a ≤ x) && increasing (x+1) xs

def inspect (v : List Nat) (cap : Nat) (xs : List Nat) : Bool :=
  decide (v.length = 171) && increasing 0 xs && xs.all (row v cap)

theorem increasing_sound {a : Nat} {xs : List Nat} (h : increasing a xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, a ≤ x := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨ha, rest⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨distinct, larger⟩ := ih rest
    grind [List.nodup_cons]

theorem decode_spec {x : Nat} (h : x < 2^171) : representsMask (decode x) x :=
  fun i => ⟨fun bit => ⟨Nat.lt_of_not_ge fun hi =>
    Bool.eq_false_iff.mp (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h
      (Nat.pow_le_pow_right (by decide) hi))) bit, bit⟩, And.right⟩

theorem free_decode {x : Nat} (h : noTriples x = true) : freeSet (decode x) := by
  intro a d ha hd last left mid
  have clear := of_decide_eq_true (List.all_eq_true.mp h (d-1) (List.mem_range.mpr (by omega)))
  have hit := congrArg (fun z : Nat => z.testBit (a-1)) clear
  simp only [decode] at left mid ⊢
  simpa only [Nat.sub_add_cancel hd, Nat.testBit_and, Nat.zero_testBit, Nat.testBit_shiftRight,
    show d + (a-1) = a+d-1 by omega, show 2*d+(a-1) = a+2*d-1 by omega, left, mid,
    Bool.true_and] using hit

theorem checked_row {v : List Nat} {cap x : Nat} (length : v.length = 171)
    (h : row v cap x = true) : eligible v cap x :=
  let conditions := (Bool.and_eq_true _ _).mp h
  let parts := (Bool.and_eq_true _ _).mp conditions.1
  let rep := decode_spec (of_decide_eq_true parts.1)
  ⟨decode x, free_decode parts.2, (mask_score v length rep) ▸
    (of_decide_eq_true conditions.2 : cap < (tariff v x).2), rep⟩

theorem checked_family {v : List Nat} {cap : Nat} {xs : List Nat}
    (h : inspect v cap xs = true) : family v cap xs :=
  let conditions := (Bool.and_eq_true _ _).mp h
  let parts := (Bool.and_eq_true _ _).mp conditions.1
  ⟨(increasing_sound parts.2).1, fun x hx => checked_row (of_decide_eq_true parts.1)
    (List.all_eq_true.mp conditions.2 x hx)⟩

theorem encode_spec (s : Sites) (k i : Nat) :
    (encode s k).testBit i = true ↔ i < k ∧ s (i+1) = true := by
  induction k with
  | zero => simp [encode]
  | succ k ih =>
    simp only [encode, Nat.testBit_or, Bool.or_eq_true, ih]
    grind

theorem present {v : List Nat} {cap x : Nat} {xs : List Nat} (hx : family v cap xs)
    (upper : atMost v cap xs.length) (he : eligible v cap x) : x ∈ xs :=
  Decidable.byContradiction fun absent =>
    Nat.not_succ_le_self _ (upper (x :: xs) ⟨List.nodup_cons.mpr ⟨absent, hx.1⟩,
      fun y hy => (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ he) (hx.2 y)⟩)

theorem cover_of_upper {v : List Nat} {cap : Nat} {xs : List Nat}
    (hx : family v cap xs) (upper : atMost v cap xs.length) : covers v cap xs :=
  fun s hs high => ⟨encode s 171, present hx upper ⟨s,hs,high,encode_spec s 171⟩, encode_spec s 171⟩

theorem cover_iff_upper {v : List Nat} {cap : Nat} {xs : List Nat}
    (hx : family v cap xs) : covers v cap xs ↔ atMost v cap xs.length := by
  refine ⟨fun full ys hy => hy.1.length_le_of_subset ?_, cover_of_upper hx⟩
  intro m hm
  obtain ⟨s,fs,high,rep⟩ := hy.2 m hm
  obtain ⟨x,hx',rep'⟩ := full s fs high
  have eq : x = m := Nat.eq_of_testBit_eq fun i =>
    Bool.eq_iff_iff.mpr ((rep' i).trans (rep i).symm)
  exact eq ▸ hx'

theorem certification (v : List Nat) (cap : Nat) (xs : List Nat)
    (valid : inspect v cap xs = true) (pass : Mask.check v cap xs = true) :
    atLeast v cap xs.length ∧
    (atMost v cap xs.length → ∀ n : Nat, feasible n ↔ n < 171) :=
  ⟨⟨xs, checked_family valid, rfl⟩, fun upper =>
    Mask.classification v cap xs (cover_of_upper (checked_family valid) upper) pass⟩

end MathProof.W53.Census
