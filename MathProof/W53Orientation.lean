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
# The two readings of a leaf
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

open Search (code)
open Census (encode)

variable {s : Sites} {p : Bool} {a b x y : W}

theorem Rep.read {j : Nat} (h : Rep s p a b) (lim : locate p j ≤ 171) :
    chosen a b j = s (locate p j) := by
  have pos : 0 < locate p j := Nat.succ_pos _
  have hj : j < 86 := by unfold locate at lim; omega
  apply Bool.eq_iff_iff.mpr
  unfold chosen
  split
  · change Lit a (42-j) ↔ _
    rw [h.1,At,show site p false (42-j) = locate p j by
      change locate p (42-(42-j)) = _
      rw [show 42-(42-j) = j by omega],Goal]
    simp only [lim,pos,true_and,and_iff_right (by omega : 42-j < 43)]
  · change Lit b (j-43) ↔ _
    rw [h.2,At,show site p true (j-43) = locate p j by
      change locate p (43+(j-43)) = _
      rw [show 43+(j-43) = j by omega],Goal]
    simp only [lim,pos,true_and,and_iff_right (by omega : j-43 < 43)]

theorem read_site (one : Rep s p a b) (two : Rep s (!p) x y)
    {i : Nat} (hi : i < 171) : reading p a b x y i = s (i+1) := by
  unfold reading
  split
  · rename_i h
    have eq : locate p (i/2) = i+1 := by
      cases p <;> simp [locate,ix] at h ⊢ <;> omega
    rw [one.read (by omega),eq]
  · rename_i h
    have eq : locate (!p) (i/2) = i+1 := by
      cases p <;> simp [locate,ix] at h ⊢ <;> omega
    rw [two.read (by omega),eq]

theorem pack_code {f : Nat → Bool} (h : ∀ i, i < 171 → f i = s (i+1)) :
    pack f 171 = code s := by
  suffices ∀ n ≤ 171, pack f n = encode s n from this _ (Nat.le_refl _)
  intro n hn
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pack,encode,ih (by omega),h n hn]

def BothWays (s : Sites) : Prop := code s ∈ Small.masks ∧ code (flip s) ∈ Small.masks

theorem on_list {ctx : Run} (book : ctx.book = Small.masks)
    (one : Rep s ctx.axis a b) (two : Rep s (!ctx.axis) x y)
    (ok : listed ctx a b x y = true) : BothWays s := by
  have h := fun i hi => read_site one two (i := i) hi
  have refl : ∀ i, i < 171 → reading ctx.axis a b x y (170-i) = flip s (i+1) := by
    intro i hi
    rw [h _ (by omega),flip,ite_eq_left (by omega),show 172-(i+1) = 170-i+1 by omega]
  simp only [listed,book,pack_code h,pack_code refl,Bool.and_eq_true,List.contains_iff_mem] at ok
  exact ok

theorem flip_pos (p : Bool) (s : Sites) (i : Nat) :
    ((ix p).toNat+i < 43 ∧ At s p false ((ix p).toNat+i)) ↔
    (i < 43 ∧ At (flip s) p true i) := by
  by_cases h : (ix p).toNat+i < 43
  · have eq : 172-site p true i = site p false ((ix p).toNat+i) := by
      cases p <;> simp [site,locate,slotNo,ix] at h ⊢ <;> omega
    have lo : site p false ((ix p).toNat+i) ≤ 171 := by
      unfold site locate slotNo; simp only [Bool.false_eq_true,ite_false]
      have := ix_small p
      omega
    have hi : site p true i ≤ 171 := by
      cases p <;> simp [ix,site,locate,slotNo] at h ⊢ <;> omega
    have pos (k : Bool) (j : Nat) : 0 < site p k j := Nat.succ_pos _
    simp only [At,Goal,h,show i < 43 by omega,lo,hi,pos,flip,ite_eq_left
      (by omega : site p true i ≤ 172),eq]
  · have gt : ¬ site p true i ≤ 171 := by
      cases p <;> simp [ix,site,locate,slotNo] at h ⊢ <;> omega
    simp [h,At,Goal,gt]

theorem mirror_read (one : Rep s p a b) (two : Rep (flip s) p x y) :
    a >>> ix p = y := by
  apply eq_bits
  intro i
  have := ix_small p
  rw [lit_right (by omega),one.1,two.2,flip_pos]

def Oriented (s : Sites) (p : Bool) : Prop := ∀ a b, Rep s p a b → ¬ (a >>> ix p) < b

theorem orient (s : Sites) (p : Bool) : Oriented s p ∨ Oriented (flip s) p := by
  apply Classical.or_iff_not_imp_left.mpr
  intro no x y hxy bad
  apply no
  intro a b hab neg
  have aux : Rep (flip (flip s)) p a b := by rw [flip_twice]; exact hab
  rw [mirror_read hxy aux] at bad
  rw [mirror_read hab hxy] at neg
  exact (UInt64.not_lt.mpr (UInt64.le_of_lt bad)) neg

structure Demand (s : Sites) (p : Bool) : Prop where
  free : freeSet s
  high : 2991 ≤ points s p
  total : 5981 ≤ points s p + points s (!p)
  facing : Oriented s p

theorem mirror_v : Search.mirror Small.values := by
  unfold Search.mirror
  decide +kernel

theorem flip_points (s : Sites) (p : Bool) : points (flip s) p = points s p := by
  rw [points,part,Search.parity_flip,Search.reflected lenV mirror_v]
  rfl

theorem suffices_oriented (h : ∀ s p, Demand s p → BothWays s) :
    Mask.covers Small.values 5980 Small.masks := by
  intro s hs high
  have yes : inside s (union (axis false) (axis true)) := by
    intro i _ _ _
    exact (Bool.or_eq_true _ _).mpr (Search.one_of_two false i)
  have both : mass Small.values s ≤ points s false + points s true := Search.split_cost lenV yes
  have choose : ∃ p, 2991 ≤ points s p ∧ 5981 ≤ points s p + points s (!p) := by
    by_cases ok : 2991 ≤ points s false
    · exact ⟨false,ok,by change 5981 ≤ points s false + points s true; omega⟩
    · exact ⟨true,by omega,by change 5981 ≤ points s true + points s false; omega⟩
  obtain ⟨p,hp,ht⟩ := choose
  refine ⟨code s,?_,Census.encode_spec s 171⟩
  rcases orient s p with facing|facing
  · exact (h s p ⟨hs,hp,ht,facing⟩).1
  · have found := (h (flip s) p ⟨flip_free hs,by rw [flip_points]; exact hp,
      by rw [flip_points,flip_points]; exact ht,facing⟩).2
    rw [flip_twice] at found
    exact found

end MathProof.W53.Engine
