module
public import MathProof.W53IndexProof
import all MathProof.W53IndexProof
public import MathProof.W53Index
import all MathProof.W53Index
import all MathProof.W53Engine
import all MathProof.W53Compact
import all MathProof.W53Blocks
import all MathProof.W53Mask
import all MathProof.W53Search
import all MathProof.W53Projection
import all MathProof.W53Census
import all MathProof.W53

/-!
# Single-bit semantics of the word operations
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

abbrev Lit (a : W) (i : Nat) : Prop := a.toNat.testBit i = true

theorem lit_lt {a : W} {i n : Nat} (size : a.toNat < 2^n) (h : Lit a i) : i < n := by
  apply Decidable.byContradiction
  intro h'
  have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le size
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h')))
  exact Bool.false_ne_true (this.symm.trans h)

theorem lit64 {a : W} {i : Nat} (h : Lit a i) : i < 64 := lit_lt a.toNat_lt h

theorem lit_or {a b : W} {i : Nat} : Lit (a ||| b) i ↔ Lit a i ∨ Lit b i := by
  simp only [Lit, UInt64.toNat_or, Nat.testBit_or, Bool.or_eq_true]

theorem lit_and {a b : W} {i : Nat} : Lit (a &&& b) i ↔ Lit a i ∧ Lit b i := by
  simp only [Lit, UInt64.toNat_and, Nat.testBit_and, Bool.and_eq_true]

theorem lit_not {a : W} {i : Nat} : Lit (~~~a) i ↔ i < 64 ∧ ¬ Lit a i := by
  change (~~~a).toBitVec.getLsbD i = true ↔ i < 64 ∧ ¬ a.toBitVec.getLsbD i = true
  simp [BitVec.getLsbD_not]

theorem lit_zero (i : Nat) : ¬ Lit 0 i := by
  simp [Lit]

theorem lit_left {a d : W} {i : Nat} (dlt : d.toNat < 64) :
    Lit (a <<< d) i ↔ i < 64 ∧ d.toNat ≤ i ∧ Lit a (i - d.toNat) := by
  simp only [Lit, UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt dlt, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]

theorem lit_right {a d : W} {i : Nat} (dlt : d.toNat < 64) :
    Lit (a >>> d) i ↔ Lit a (d.toNat + i) := by
  simp only [Lit, UInt64.toNat_shiftRight, Nat.mod_eq_of_lt dlt, Nat.testBit_shiftRight]

theorem shift_source {a d : W} {i : Nat} (dlt : d.toNat < 64) (h : Lit (a <<< d) i) :
    ∃ j, Lit a j ∧ i = j + d.toNat :=
  let z := (lit_left dlt).mp h
  ⟨_,z.2.2,(Nat.sub_add_cancel z.2.1).symm⟩

theorem flag_nat {d : W} (hd : d.toNat < 64) : (flag d).toNat = 2^d.toNat := by
  rw [flag,UInt64.toNat_shiftLeft,Nat.mod_eq_of_lt hd,
    show (1 : W).toNat = 1 by rfl, Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hd)

theorem lit_flag {d : W} {i : Nat} (hd : d.toNat < 64) :
    Lit (flag d) i ↔ i = d.toNat := by
  simp only [Lit, flag_nat hd, Nat.testBit_two_pow, decide_eq_true_eq]
  exact eq_comm

theorem pivot_lit {a d : W} (hd : d.toNat < 64) (h : (a &&& flag d != 0) = true) :
    Lit a d.toNat := by
  apply Decidable.byContradiction
  intro no
  have zero : a &&& flag d = 0 := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    change Lit (a &&& flag d) j ↔ Lit 0 j
    rw [lit_and,lit_flag hd]
    exact ⟨fun z => False.elim (no (z.2 ▸ z.1)), fun z => False.elim (lit_zero _ z)⟩
  simp [zero] at h

theorem lit_other {a d : W} {i : Nat} (hd : d.toNat < 64) (ne : i ≠ d.toNat) :
    Lit (a ^^^ flag d) i ↔ Lit a i := by
  simp [Lit,UInt64.toNat_xor, Nat.testBit_xor, flag_nat hd, Ne.symm ne]

theorem smaller_and (a b : W) : (a &&& b).toNat ≤ a.toNat := by
  rw [UInt64.toNat_and]; exact Nat.and_le_left

theorem xor_small {a d : W} (ha : a.toNat < 2^43) (hd : d.toNat < 43) :
    (a ^^^ flag d).toNat < 2^43 := by
  rw [UInt64.toNat_xor, flag_nat (by omega : d.toNat < 64)]
  exact Nat.xor_lt_two_pow ha (Nat.pow_lt_pow_right (by decide) hd)

theorem eq_bits {x y : W} (h : ∀ i, Lit x i ↔ Lit y i) : x = y :=
  UInt64.toNat_inj.mp (Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr (h i))

def LinearOr (f : W → W) := ∀ x y, f (x ||| y) = f x ||| f y

theorem LinearOr.merge {f g} (hf : LinearOr f) (hg : LinearOr g) :
    LinearOr (fun x => f x ||| g x) := by
  intro x y
  dsimp only
  rw [hf,hg]
  apply eq_bits
  intro i
  simp only [lit_or]
  grind

theorem LinearOr.mask {f} (hf : LinearOr f) (m : W) : LinearOr (fun x => f x &&& m) := by
  intro x y
  dsimp only
  rw [hf]
  apply eq_bits
  intro i
  simp only [lit_or,lit_and]
  grind

theorem LinearOr.left {f} (hf : LinearOr f) (d : W) (hd : d.toNat < 64) :
    LinearOr (fun x => f x <<< d) := by
  intro x y
  dsimp only
  rw [hf]
  apply eq_bits
  intro i
  simp only [lit_left hd,lit_or]
  grind

theorem LinearOr.right {f} (hf : LinearOr f) (d : W) (hd : d.toNat < 64) :
    LinearOr (fun x => f x >>> d) := by
  intro x y
  dsimp only
  rw [hf]
  apply eq_bits
  intro i
  simp only [lit_right hd,lit_or]

theorem LinearOr.phase {f} (hf : LinearOr f) (d m : W) (hd : d.toNat < 64) :
    LinearOr (fun x => ((f x >>> d) &&& m) ||| ((f x &&& m) <<< d)) :=
  ((hf.right d hd).mask m).merge ((hf.mask m).left d hd)

theorem across_or : LinearOr across := by
  have h0 : LinearOr (fun x => x) := fun _ _ => rfl
  have h1 := h0.phase 1 0x5555555555555555 (by decide)
  have h2 := h1.phase 2 0x3333333333333333 (by decide)
  have h3 := h2.phase 4 0x0f0f0f0f0f0f0f0f (by decide)
  have h4 := h3.phase 8 0x00ff00ff00ff00ff (by decide)
  have h5 := h4.phase 16 0x0000ffff0000ffff (by decide)
  have h6 := (h5.right 32 (by decide)).merge (h5.left 32 (by decide))
  exact h6.right 21 (by decide)

theorem across_unit : ∀ i : Fin 64,
    across (flag (word i.val)) = if i.val < 43 then flag (word (42-i.val)) else 0 := by
  decide +kernel

theorem lit_power {i n : Nat} (h : n < 64) : Lit (flag (word n)) i ↔ i = n := by
  have e := word_nat (by omega : n < 2^64)
  rw [lit_flag (show (word n).toNat < 64 by omega), e]

theorem mask_pow {i n : Nat} (h : n ≤ 64) :
    Lit (word (2^n-1)) i ↔ i < n := by
  have hn : 2^n-1 < (2:Nat)^64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) h
    omega
  simp only [Lit,word_nat hn,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]

theorem decompose (x : W) (n : Nat) (hn : n < 64) (bound : x.toNat < 2^(n+1)) :
    x = (x &&& word (2^n-1)) ||| (if Lit x n then flag (word n) else 0) := by
  apply eq_bits
  intro i
  rw [lit_or,lit_and,mask_pow (Nat.le_of_lt hn)]
  have := fun h : Lit x i => lit_lt bound h
  split
  · rw [lit_power hn]
    grind
  · have := lit_zero i
    grind

theorem across_lit (x : W) {i : Nat} (hi : i < 43) :
    Lit (across x) i ↔ Lit x (42-i) := by
  suffices ∀ n ≤ 64, ∀ z : W, z.toNat < 2^n →
      (Lit (across z) i ↔ Lit z (42-i)) from this 64 (Nat.le_refl _) x x.toNat_lt
  intro n
  induction n with
  | zero =>
    intro _ z h
    have hz : z = 0 := UInt64.toNat_inj.mp (by simp; omega)
    rw [hz,show across 0 = 0 by decide +kernel]
    simp only [lit_zero]
  | succ n ih =>
    intro n64 z hz
    have hn : n < 64 := by omega
    have cut : (z &&& word (2^n-1)).toNat < 2^n := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      apply Bool.eq_false_iff.mpr
      intro h
      exact Nat.not_lt_of_ge hj ((mask_pow (by omega : n ≤ 64)).mp (lit_and.mp h).2)
    rw [decompose z n hn hz,across_or,lit_or,lit_or,ih (by omega) _ cut]
    split
    · have val := across_unit ⟨n,hn⟩
      change across (flag (word n)) = if n < 43 then flag (word (42-n)) else 0 at val
      rw [val,lit_power hn]
      split
      · rw [lit_power (by omega),show (i = 42-n) = (42-i = n) by apply propext; omega]
      · simp only [lit_zero,or_false,show 42-i ≠ n by omega]
    · rw [show across 0 = 0 by decide +kernel]
      simp only [lit_zero,or_false]

end MathProof.W53.Engine
