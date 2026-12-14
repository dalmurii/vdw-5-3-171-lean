module
public import MathProof.W53Orientation
import all MathProof.W53Orientation
public import MathProof.W53Scores
import all MathProof.W53Scores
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
# Every remaining target occurs in the second pass
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

variable {s : Sites} {p side : Bool} {a b g h d l r x y c e u v t : W}
variable {ctx : Run} {n : Nat}

theorem take_second (free : freeSet s) (hd : d.toNat < 43)
    (atD : At s (!p) side d.toNat)
    (w : Track s (!p) side l x) (other : Support s (!p) (!side) y)
    (rev : Rev s (!p) side c) (first : Packed s p side g) :
    Track s (!p) side ((l ^^^ flag d) &&& ~~~(nearBan d c y ||| inward (nearer p side) d g))
      (x ||| flag d) := by
  apply w.take hd atD
  intro i hi ne atI hit
  exact (lit_or.mp hit).elim (avoid_near free hd hi ne atD atI rev other)
    (first.avoid free hd hi atD atI)

theorem at_leaf (book : ctx.book = Small.masks) (want : Demand s ctx.axis)
    (one : Rep s ctx.axis a b)
    (left : Track s (!ctx.axis) false l x) (right : Track s (!ctx.axis) true r y)
    (score : Count (!ctx.axis) (points s ctx.axis) n x y t) (endp : (l ||| r == 0) = true)
    (ok : (t < 5981 || listed ctx a b x y) = true) : BothWays s := by
  apply on_list book one (stop_rep left right endp)
  have large := score.enough left right want.total endp
  exact ((Bool.or_eq_true _ _).mp ok).resolve_left (fun h => large (of_decide_eq_true h))

theorem small_checked {d : W} (h : ¬ (!small d) = true) : d.toNat < 43 := by
  simp only [small,Bool.not_eq_true',decide_eq_false_iff_not,Decidable.not_not] at h
  exact UInt64.lt_iff_toNat_lt.mp h

theorem sr_lt (hd : d.toNat < 43) : ((43:W)+d).toNat < 86 := by
  rw [add_nat (by simp only [UInt64.reduceToNat];omega),show (43:W).toNat = 43 by rfl]
  omega

theorem sl_lt (hd : d.toNat < 43) : ((42:W)-d).toNat < 86 := by
  rw [sub_nat (by simp only [UInt64.reduceToNat];omega),show (42:W).toNat = 42 by rfl]
  omega

theorem tail_ok (book : ctx.book = Small.masks) (last : ctx.last = bank (!ctx.axis))
    (want : Demand s ctx.axis)
    (one : Rep s ctx.axis a b) (gl : Packed s ctx.axis false g) (hr : Packed s ctx.axis true h)
    (left : Track s (!ctx.axis) false l x) (right : Track s (!ctx.axis) true r y)
    (cl : Rev s (!ctx.axis) false c) (er : Rev s (!ctx.axis) true e)
    (ul : Far s (!ctx.axis) false u) (vr : Far s (!ctx.axis) true v)
    (score : Count (!ctx.axis) (points s ctx.axis) n x y t)
    (ok : tail ctx a b g h n l r x y c e u v t = true) : BothWays s := by
  induction n generalizing l r x y c e u v t with
  | zero =>
    rw [tail,Bool.and_eq_true] at ok
    exact at_leaf book want one left right score ok.1 ok.2
  | succ n ih =>
    rw [tail] at ok
    split at ok
    · exact at_leaf book want one left right score (by assumption) ok
    have pr := score.plenty want.free left right want.total
    rw [last] at ok
    simp only [ite_eq_right pr] at ok
    generalize next (l ||| r) = z at ok
    split at ok
    · exact False.elim (Bool.false_ne_true ok)
    rename_i hz
    have hd := small_checked hz
    split at ok
    · rw [Bool.and_eq_true] at ok
      by_cases mem : At s (!ctx.axis) true z.toNat
      · exact ih (left.across_arm ul want.free hd mem)
          (take_second want.free hd mem right left.selected er hr)
          cl (er.grow hd mem) ul (vr.grow hd mem)
          (score.bump (sr_lt hd) (add_r _ _ _ hd)) ok.1
      · exact ih left (right.drop hd mem) cl er ul vr score.less ok.2
    split at ok
    · rw [Bool.and_eq_true] at ok
      by_cases mem : At s (!ctx.axis) false z.toNat
      · exact ih (take_second want.free hd mem left right.selected cl gl)
          (right.across_arm vr want.free hd mem)
          (cl.grow hd mem) er (ul.grow hd mem) vr
          (score.bump (sl_lt hd) (add_l _ _ _ hd)) ok.1
      · exact ih (left.drop hd mem) right cl er ul vr score.less ok.2
    · exact False.elim (Bool.false_ne_true ok)

theorem end_ok {lo hi : W} {f : Nat} (book : ctx.book = Small.masks)
    (last : ctx.last = bank (!ctx.axis)) (want : Demand s ctx.axis)
    (left : Track s ctx.axis false l a) (right : Track s ctx.axis true r b)
    (gl : Packed s ctx.axis false g) (hr : Packed s ctx.axis true h)
    (bar : Barred s ctx.axis lo hi) (score : Total ctx.axis n a b f)
    (endp : (l ||| r == 0) = true) (ok : endFirst ctx a b g h lo hi f = true) :
    BothWays s := by
  obtain ⟨enough,transfer⟩ := score.transfer left right endp
  have one := stop_rep left right endp
  have keep := want.facing a b one
  have big := want.high
  have cut : ¬ f < 2991 := by omega
  simp only [endFirst,Bool.or_eq_true,decide_eq_true_eq,cut,keep,or_self,ite_false] at ok
  have lCross : Far s (!ctx.axis) false (crossStart (!ctx.axis) (source g) b) :=
    gl.cross right.selected
  have rCross : Far s (!ctx.axis) true (crossStart ctx.axis (source h) a) := by
    have h' := hr.cross left.selected
    simp only [nearer,ite_true,Bool.not_not] at h'
    exact h'
  exact tail_ok book last want one gl hr bar.start_l bar.start_r
    (fun _ h => False.elim (lit_zero _ h)) (fun _ h => False.elim (lit_zero _ h))
    lCross rCross transfer ok

end MathProof.W53.Engine
