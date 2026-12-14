module
public import MathProof.W53Tracks
import all MathProof.W53Tracks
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
# Scores and storage limits
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

variable {s : Sites} {p side : Bool} {a b d l r j : W}

theorem empty_cost (p : Bool) : cost p 0 0 = 0 := by
  cases p <;> decide +kernel

theorem budget_stop (wl : Track s p false l a) (wr : Track s p true r b)
    (endp : (l ||| r == 0) = true) : points s p ≤ cost p a b := by
  apply Search.mono lenV
  intro i pos lim mem
  have both := tracks_inside wl wr i pos lim mem
  have zero (i : Nat) : ¬ (Lit l i ∨ Lit r i) := by
    rw [←lit_or,beq_iff_eq.mp endp]
    exact lit_zero i
  rcases (Bool.or_eq_true _ _).mp both with ok|bad
  · exact ok
  have bit := ((Bool.and_eq_true _ _).mp bad).2
  simp only [present,arms] at bit
  split at bit
  · exact False.elim (zero _ (.inl bit))
  · exact False.elim (zero _ (.inr bit))

theorem rate_max (p : Bool) (h : j.toNat < 86) :
    atKey (bank p).rate j ≤ 281 := by
  have val : ∀ p : Bool, ∀ i : Fin 86, Small.values[2*i.val+(ix p).toNat]?.getD 0 ≤ 281 := by
    decide +kernel
  rw [rate_eq p j h]
  exact val p ⟨_,h⟩

theorem rate_cell (p side : Bool) (hd : d.toNat < 43) :
    atKey (bank p).rate (cell side d) = Machine.price Small.values (site p side d.toNat) := by
  have hj : (cell side d).toNat < 86 := by rw [cell_eq side hd]; exact within hd
  rw [rate_eq p _ hj, cell_eq _ hd]
  simp only [Machine.price,site,locate,Nat.add_sub_cancel]

theorem add_l (p : Bool) (a b : W) (hd : d.toNat < 43) :
    cost p (a ||| flag d) b ≤ cost p a b + atKey (bank p).rate (42-d) := by
  rw [show (42:W)-d = cell false d by rfl,rate_cell _ _ hd]
  refine Nat.le_trans (Search.mono lenV ?_) (Machine.put_score lenV _ _)
  intro i pos lim mem
  obtain ⟨on,h⟩ := (Bool.and_eq_true _ _).mp mem
  simp only [put,offered,on,Bool.true_and, Bool.or_eq_true,decide_eq_true_eq,
    present,arms] at h ⊢
  split at h
  · rename_i low
    rw [ite_eq_left low]
    rcases lit_or.mp h with old|now
    · exact .inl old
    · have eq := (lit_flag (by omega : d.toNat < 64)).mp now
      right
      change i = locate p (42-d.toNat)
      rw [show 42-d.toNat = (i-1)/2 by omega, back pos on]
  · rename_i far
    rw [ite_eq_right far]
    exact .inl h

theorem add_r (p : Bool) (a b : W) (hd : d.toNat < 43) :
    cost p a (b ||| flag d) ≤ cost p a b + atKey (bank p).rate (43+d) := by
  rw [show (43:W)+d = cell true d by rfl,rate_cell _ _ hd]
  refine Nat.le_trans (Search.mono lenV ?_) (Machine.put_score lenV _ _)
  intro i pos lim mem
  obtain ⟨on,h⟩ := (Bool.and_eq_true _ _).mp mem
  simp only [put,offered,on,Bool.true_and,Bool.or_eq_true,decide_eq_true_eq,
    present,arms] at h ⊢
  split at h
  · rename_i low
    rw [ite_eq_left low]
    exact .inl h
  · rename_i far
    rw [ite_eq_right far]
    rcases lit_or.mp h with old|now
    · exact .inl old
    · have eq := (lit_flag (by omega : d.toNat < 64)).mp now
      right
      change i = locate p (43+d.toNat)
      rw [show 43+d.toNat = (i-1)/2 by omega, back pos on]

/-- At most 172 additions of a score at most 281. -/
structure Count (p : Bool) (base n : Nat) (x y t : W) : Prop where
  ample : base + cost p x y ≤ t.toNat
  limit : t.toNat + 281*n ≤ 281*172

variable {base n : Nat} {x y t : W}

theorem Count.less (old : Count p base (n+1) a b t) : Count p base n a b t :=
  ⟨old.ample,by have := old.limit; omega⟩

theorem Count.bump (old : Count p base (n+1) a b t) (hj : j.toNat < 86)
    (h : cost p x y ≤ cost p a b + atKey (bank p).rate j) :
    Count p base n x y (t + word (atKey (bank p).rate j)) := by
  have r := rate_max p hj
  have size := old.limit
  have paid := old.ample
  have inc : (t + word (atKey (bank p).rate j)).toNat =
      t.toNat + atKey (bank p).rate j := by
    rw [add_nat,word_nat (by omega)]
    rw [word_nat (by omega)]
    omega
  exact ⟨by omega,by omega⟩

theorem Count.plenty (old : Count p base n a b t) (free : freeSet s)
    (wl : Track s p false l a) (wr : Track s p true r b)
    (need : 5981 ≤ base + points s p) :
    ¬ t + bound (bank p) l r < 5981 := by
  have upper := estimate_bound (bank p) l r
  have cap := budget free wl wr
  unfold estimate at upper cap
  have size := old.limit
  have paid := old.ample
  rw [UInt64.lt_iff_toNat_lt,add_nat (by omega),show (5981:W).toNat = 5981 by rfl]
  omega

theorem Count.enough (old : Count p base n a b t)
    (wl : Track s p false l a) (wr : Track s p true r b)
    (need : 5981 ≤ base + points s p) (endp : (l ||| r == 0) = true) :
    ¬ t < 5981 := by
  have cap := budget_stop wl wr endp
  have paid := old.ample
  rw [UInt64.lt_iff_toNat_lt,show (5981:W).toNat = 5981 by rfl]
  omega

structure Total (p : Bool) (n : Nat) (x y : W) (f : Nat) : Prop where
  ample : cost p x y ≤ f
  limit : f + 281*n ≤ 281*86

variable {f : Nat}

theorem Total.less (old : Total p (n+1) a b f) : Total p n a b f :=
  ⟨old.ample,by have := old.limit; omega⟩

theorem Total.bump (old : Total p (n+1) a b f) (hj : j.toNat < 86)
    (h : cost p x y ≤ cost p a b + atKey (bank p).rate j) :
    Total p n x y (f + atKey (bank p).rate j) := by
  have r := rate_max p hj
  have size := old.limit
  have paid := old.ample
  exact ⟨by omega,by omega⟩

theorem Total.plenty (old : Total p n a b f) (free : freeSet s)
    (wl : Track s p false l a) (wr : Track s p true r b)
    (need : 2991 ≤ points s p) :
    ¬ f + estimate (bank p) l r < 2991 := by
  have cap := budget free wl wr
  have paid := old.ample
  omega

theorem Total.transfer (old : Total p n a b f)
    (wl : Track s p false l a) (wr : Track s p true r b)
    (endp : (l ||| r == 0) = true) :
    points s p ≤ f ∧ Count (!p) (points s p) 86 0 0 (word f) := by
  have cap := budget_stop wl wr endp
  have paid := old.ample
  have size := old.limit
  have tr := word_nat (by omega : f < 2^64)
  have zero := empty_cost (!p)
  exact ⟨by omega,by constructor <;> omega⟩

end MathProof.W53.Engine
