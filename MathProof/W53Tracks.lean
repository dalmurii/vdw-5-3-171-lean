module
public import MathProof.W53Middle
import all MathProof.W53Middle
public import MathProof.W53Positions
import all MathProof.W53Positions
public import MathProof.W53Bits
import all MathProof.W53Bits
public import MathProof.W53IndexProof
import all MathProof.W53IndexProof
public import MathProof.W53Machine
import all MathProof.W53Machine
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
# Candidate sets during a run
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000


/-- Every still needed target point is either selected or available. -/
structure Track (s : Sites) (p side : Bool) (l a : W) : Prop where
  size : l.toNat < 2^43
  selected : Support s p side a
  covers : ∀ i, i < 43 → At s p side i → Lit a i ∨ Lit l i

variable {s : Sites} {p side : Bool} {a b d l r c x y u v : W}

theorem Track.drop (w : Track s p side l a) (hd : d.toNat < 43) (neg : ¬ At s p side d.toNat) :
    Track s p side (l ^^^ flag d) a := by
  refine ⟨xor_small w.size hd,w.selected,?_⟩
  intro i hi mem
  have ne : i ≠ d.toNat := by intro eq; exact neg (eq ▸ mem)
  rw [lit_other (by omega) ne]
  exact w.covers i hi mem

theorem Track.take {ban : W} (w : Track s p side l a) (hd : d.toNat < 43)
    (mem : At s p side d.toNat)
    (ok : ∀ i, i < 43 → i ≠ d.toNat → At s p side i → ¬ Lit ban i) :
    Track s p side ((l ^^^ flag d) &&& ~~~ban) (a ||| flag d) := by
  refine ⟨Nat.lt_of_le_of_lt (smaller_and _ _) (xor_small w.size hd),
    w.selected.grow hd mem,?_⟩
  intro i hi atI
  rw [lit_or,lit_flag (by omega), lit_and,lit_not]
  by_cases he : i = d.toNat
  · exact .inl (.inr he)
  rw [lit_other (by omega) he]
  rcases w.covers i hi atI with ha|hl
  · exact .inl (.inl ha)
  · exact .inr ⟨hl,by omega,ok i hi he atI⟩

theorem Track.across_arm (w : Track s p side l a) (far : Far s p side u)
    (free : freeSet s) (hd : d.toNat < 43) (atD : At s p (!side) d.toNat) :
    Track s p side (l &&& ~~~farBan d u) a := by
  refine ⟨Nat.lt_of_le_of_lt (smaller_and _ _) w.size,w.selected,?_⟩
  intro i hi atI
  refine (w.covers i hi atI).imp_right ?_
  intro h
  rw [lit_and,lit_not]
  exact ⟨h,by omega,far.avoid free hd hi atD atI⟩

theorem low_mask {i : Nat} : Lit 8796093022207 i ↔ i < 43 :=
  mask_pow (n := 43) (by decide)

theorem low_size (x : W) : (across x).toNat < 2^43 := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro bad
  unfold across at bad
  have h := lit64 ((lit_right (by decide : (21:W).toNat < 64)).mp bad)
  simp only [UInt64.reduceToNat] at h
  omega

theorem high_size (p : Bool) : (splitMask p).toNat < 2^43 := by cases p <;> decide

theorem right_valid {i : Nat} (hi : i < 43) (mem : At s p true i) : Lit (splitMask p) i := by
  cases p
  · exact low_mask.mpr hi
  · have lim := mem.2.1
    simp [site,locate,slotNo,ix] at lim
    exact (mask_pow (n := 42) (by decide)).mpr (by omega)

theorem start_l (s : Sites) (p : Bool) : Track s p false 8796093022207 0 :=
  ⟨by decide,fun i h => False.elim (lit_zero i h),
   fun _ hi _ => Or.inr (low_mask.mpr hi)⟩

theorem start_r (s : Sites) (p : Bool) : Track s p true (splitMask p) 0 :=
  ⟨high_size p,fun i h => False.elim (lit_zero i h),
   fun _ hi mem => Or.inr (right_valid hi mem)⟩

theorem Barred.start_l {lo hi} (h : Barred s p lo hi) :
    Track s (!p) false (across (~~~lo &&& 8796093022207)) 0 := by
  refine ⟨low_size _, fun i ht => False.elim (lit_zero i ht), ?_⟩
  intro i hi mem
  right
  rw [across_lit _ hi, lit_and, lit_not, low_mask]
  exact ⟨⟨by omega, fun hl => h.1 (42-i) (by omega) hl mem⟩,by omega⟩

theorem Barred.start_r {lo hi} (h : Barred s p lo hi) :
    Track s (!p) true (~~~hi &&& splitMask (!p)) 0 := by
  refine ⟨?_,fun i ht => False.elim (lit_zero i ht),?_⟩
  · rw [UInt64.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (high_size _)
  intro i hi mem
  right
  rw [lit_and,lit_not]
  exact ⟨⟨by omega,fun hl => h.2 i hi hl mem⟩,right_valid hi mem⟩

def Rep (s : Sites) (p : Bool) (a b : W) : Prop :=
  (∀ i, Lit a i ↔ i < 43 ∧ At s p false i) ∧
  (∀ i, Lit b i ↔ i < 43 ∧ At s p true i)

theorem stop_rep (wl : Track s p false l a) (wr : Track s p true r b)
    (endp : (l ||| r == 0) = true) : Rep s p a b := by
  have zero (i : Nat) : ¬ (Lit l i ∨ Lit r i) := by
    rw [←lit_or, beq_iff_eq.mp endp]
    exact lit_zero _
  exact ⟨fun i => ⟨wl.selected i,fun h => (wl.covers i h.1 h.2).resolve_right
      (fun h => zero i (.inl h))⟩,
    fun i => ⟨wr.selected i,fun h => (wr.covers i h.1 h.2).resolve_right
      (fun h => zero i (.inr h))⟩⟩

theorem back {i : Nat} (pos : 0 < i) (active : axis p i = true) :
    locate p ((i-1)/2) = i := by
  cases p <;> simp [axis,locate,ix] at active ⊢ <;> omega

def part (s : Sites) (p : Bool) := meet s (axis p)

theorem tracks_inside (wl : Track s p false l a) (wr : Track s p true r b) :
    inside (part s p) (union (offered p (arms a b)) (offered p (arms l r))) := by
  intro i pos lim mem
  obtain ⟨yes,on⟩ := (Bool.and_eq_true _ _).mp mem
  have ht := back pos on
  simp only [union,offered,on,Bool.true_and,Bool.or_eq_true, present,arms]
  split
  · have he : site p false (42-(i-1)/2) = i := by
      change locate p (42-(42-(i-1)/2)) = i
      rw [show 42-(42-(i-1)/2) = (i-1)/2 by omega,ht]
    apply wl.covers _ (by omega)
    unfold At; rw [he]
    exact ⟨pos,lim,yes⟩
  · have he : site p true ((i-1)/2-43) = i := by
      change locate p (43+((i-1)/2-43)) = i
      rw [show 43+((i-1)/2-43) = (i-1)/2 by omega,ht]
    apply wr.covers _ (by omega)
    unfold At; rw [he]
    exact ⟨pos,lim,yes⟩

theorem lenV : Small.values.length = 171 := by decide +kernel

def points (s : Sites) (p : Bool) := mass Small.values (part s p)
def cost (p : Bool) (a b : W) := mass Small.values (offered p (arms a b))

theorem budget (free : freeSet s) (wl : Track s p false l a) (wr : Track s p true r b) :
    points s p ≤ cost p a b + estimate (bank p) l r := by
  rw [estimate_exact]
  exact Blocks.safe lenV (audit p) (s := arms l r) ⟨wl.size,wr.size⟩
    (inside_free (Search.first _ _) free) (tracks_inside wl wr)

end MathProof.W53.Engine
