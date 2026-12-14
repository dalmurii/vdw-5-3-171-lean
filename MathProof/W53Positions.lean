module
public import MathProof.W53Bits
import all MathProof.W53Bits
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
# Positions, reflection of the arms and progressions
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

def locate (p : Bool) (j : Nat) := 2*j + (ix p).toNat + 1
def slotNo (side : Bool) (i : Nat) := if side then 43+i else 42-i
def site (p side : Bool) (i : Nat) := locate p (slotNo side i)
def Goal (s : Sites) (i : Nat) : Prop := 0 < i ∧ i ≤ 171 ∧ s i = true
def At (s : Sites) (p side : Bool) (i : Nat) : Prop := Goal s (site p side i)

theorem no_middle {s : Sites} {x y z : Nat} (free : freeSet s)
    (hx : Goal s x) (hy : Goal s y) (hz : Goal s z)
    (ne : x ≠ z) (eq : x + z = 2*y) : False := by
  have asc {a b : Nat} (ha : Goal s a) (hb : Goal s b) (lt : a < b)
      (mid : a+b = 2*y) : False := by
    have bad := free a (y-a) ha.1 (by omega) (by have := hb.2.1; omega) ha.2.2
    rw [show a + (y-a) = y by omega, show a + 2*(y-a) = b by omega] at bad
    exact Bool.eq_false_iff.mp (bad hy.2.2) hb.2.2
  by_cases h : x < z
  · exact asc hx hz h eq
  · exact asc hz hx (by omega) (by omega)

theorem ix_small (p : Bool) : (ix p).toNat ≤ 1 := by cases p <;> decide

theorem within {side : Bool} {i : Nat} (h : i < 43) : slotNo side i < 86 := by
  unfold slotNo; split <;> omega

theorem same_arm {s : Sites} {p side : Bool} {i d j : Nat}
    (free : freeSet s) (atI : At s p side i) (atD : At s p side d)
    (atJ : At s p side j) (hi : i < 43) (hd : d < 43) (hj : j < 43)
    (ne : i ≠ d) (eq : i+j = 2*d) : False := by
  apply no_middle free atI atD atJ
  all_goals cases side <;> simp only [site,locate,slotNo,Bool.false_eq_true,
    ite_false,ite_true] <;> omega

theorem other_arm {s : Sites} {p side : Bool} {i d j : Nat}
    (free : freeSet s) (atI : At s p side i) (atD : At s p side d)
    (atJ : At s p (!side) j) (hi : i < 43) (hd : d < 43) (hj : j < 43)
    (eq : i = 2*d+1+j) : False := by
  apply no_middle free atI atD atJ
  all_goals cases side <;> simp [site,locate,slotNo] <;> omega

def nearer (p side : Bool) : Bool := if side then !p else p

theorem diagonal {s : Sites} {p side : Bool} {i d j : Nat}
    (free : freeSet s) (atI : At s (!p) side i) (atD : At s (!p) side d)
    (atJ : At s p side j) (hi : i < 43) (hd : d < 43) (hj : j < 43)
    (eq : i+d+(if nearer p side then 2 else 0) = 2*j+1) : False := by
  apply no_middle free atI atJ atD
  all_goals cases side <;> cases p <;> simp [site,locate,slotNo,nearer,ix] at eq ⊢ <;> omega

def Support (s : Sites) (p side : Bool) (a : W) : Prop :=
  ∀ i, Lit a i → i < 43 ∧ At s p side i

def Rev (s : Sites) (p side : Bool) (c : W) : Prop :=
  ∀ j, Lit c j → ∃ i < 43, j+i = 42 ∧ At s p side i

def Packed (s : Sites) (p side : Bool) (u : W) : Prop :=
  ∀ j, Lit u j → ∃ i < 43, At s p side i ∧
    ((i < 22 ∧ j = 2*i+1) ∨ (22 ≤ i ∧ j+45 = 2*i+1))

def Far (s : Sites) (p side : Bool) (u : W) : Prop :=
  ∀ i, i < 43 → Lit u i → ∃ m, Goal s m ∧ site p (!side) 0 + site p side i = 2*m

theorem Far.avoid {s : Sites} {p side : Bool} {u d : W} {i : Nat}
    (far : Far s p side u) (free : freeSet s) (hd : d.toNat < 43) (hi : i < 43)
    (atD : At s p (!side) d.toNat) (atI : At s p side i) : ¬ Lit (farBan d u) i := by
  intro bad
  obtain ⟨j,hj,e⟩ := shift_source (by omega : d.toNat < 64) bad
  obtain ⟨m,hm,mid⟩ := far j (by omega) hj
  apply no_middle free atD hm atI
  all_goals cases side <;> simp [site,locate,slotNo] at mid ⊢ <;> omega

theorem add_nat {a b : W} (h : a.toNat+b.toNat < 2^64) :
    (a+b).toNat = a.toNat+b.toNat := by
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt h]

theorem sub_nat {a b : W} (h : b.toNat ≤ a.toNat) :
    (a-b).toNat = a.toNat-b.toNat :=
  UInt64.toNat_sub_of_le a b (UInt64.le_iff_toNat_le.mpr h)

variable {s : Sites} {p side : Bool} {a c u d : W}

theorem Support.grow (old : Support s p side a) (hd : d.toNat < 43)
    (mem : At s p side d.toNat) : Support s p side (a ||| flag d) := by
  intro i h
  rcases lit_or.mp h with prev|now
  · exact old i prev
  · rw [(lit_flag (by omega : d.toNat < 64)).mp now]
    exact ⟨hd,mem⟩

theorem Rev.grow (old : Rev s p side c) (hd : d.toNat < 43)
    (mem : At s p side d.toNat) : Rev s p side (c ||| flag (42-d)) := by
  have id : ((42:W)-d).toNat = 42-d.toNat := sub_nat (by change d.toNat ≤ 42; omega)
  intro i h
  rcases lit_or.mp h with prev|now
  · exact old i prev
  · rw [(lit_flag (by omega : ((42:W)-d).toNat < 64)).mp now]
    exact ⟨_,hd,by omega,mem⟩

theorem Packed.grow (old : Packed s p side u) (hd : d.toNat < 43)
    (mem : At s p side d.toNat) : Packed s p side (u ||| packedBit d) := by
  intro i h
  rcases lit_or.mp h with prev|now
  · exact old i prev
  refine ⟨_,hd,mem,?_⟩
  have eq : (d+d).toNat = d.toNat+d.toNat := add_nat (by omega)
  simp only [packedBit,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat] at now
  split at now
  · have ad : (d+d+1).toNat = d.toNat+d.toNat+1 :=
      (add_nat (by simp only [eq,UInt64.reduceToNat]; omega)).trans (by rw [eq]; rfl)
    have := (lit_flag (by omega : (d+d+1).toNat < 64)).mp now
    omega
  · have ad : (d+d-44).toNat = d.toNat+d.toNat-44 :=
      (sub_nat (by simp only [eq,UInt64.reduceToNat]; omega)).trans (by rw [eq]; rfl)
    have := (lit_flag (by omega : (d+d-44).toNat < 64)).mp now
    omega

theorem avoid_near {i : Nat} (free : freeSet s) (hd : d.toNat < 43) (hi : i < 43)
    (ne : i ≠ d.toNat) (atD : At s p side d.toNat) (atI : At s p side i)
    (rev : Rev s p side c) (prev : Support s p (!side) a) :
    ¬ Lit (nearBan d c a) i := by
  have eq : (d+d).toNat = d.toNat+d.toNat := add_nat (by omega)
  intro bad
  simp only [nearBan,UInt64.le_iff_toNat_le,UInt64.reduceToNat,eq] at bad
  split at bad
  · rcases lit_or.mp bad with same|other
    · have e : (42-(d+d)).toNat = 42-(d.toNat+d.toNat) :=
        (sub_nat (by simp only [eq,UInt64.reduceToNat]; omega)).trans (by rw [eq]; rfl)
      obtain ⟨j,hj,m,atJ⟩ := rev _ ((lit_right (by omega : (42-(d+d)).toNat < 64)).mp same)
      exact same_arm free atI atD atJ hi hd hj ne (by omega)
    · have e : (d+d+1).toNat = d.toNat+d.toNat+1 :=
        (add_nat (by simp only [eq,UInt64.reduceToNat]; omega)).trans (by rw [eq]; rfl)
      obtain ⟨j,lit,m⟩ := shift_source (by omega : (d+d+1).toNat < 64) other
      have h := prev j lit
      exact other_arm free atI atD h.2 hi hd h.1 (by omega)
  · have e : (d+d-42).toNat = d.toNat+d.toNat-42 :=
      (sub_nat (by simp only [eq,UInt64.reduceToNat]; omega)).trans (by rw [eq]; rfl)
    obtain ⟨k,lit,m⟩ := shift_source (by omega : (d+d-42).toNat < 64) bad
    obtain ⟨j,hj,t,atJ⟩ := rev k lit
    exact same_arm free atI atD atJ hi hd hj ne (by omega)

end MathProof.W53.Engine
