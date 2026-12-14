module
public import MathProof.W53Workers
import all MathProof.W53Workers
public import MathProof.W53Tail
import all MathProof.W53Tail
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
# Proof of correctness of the two-pass check
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

theorem front_ok {s : Sites} {p : Bool} {n f : Nat} {l r a b c e u v ev od lo hi k : W}
    (want : Demand s p) (left : Track s p false l a) (right : Track s p true r b)
    (cl : Rev s p false c) (er : Rev s p true e)
    (gl : Packed s p false u) (hr : Packed s p true v)
    (alt : Alternating s p ev od) (bar : Barred s p lo hi)
    (score : Total p n a b f) (depth : k.toNat+n ≤ 86)
    (ok : Ready k (fun j => front (worker p j) n l r a b c e u v ev od lo hi k f)) :
    BothWays s := by
  induction n generalizing l r a b c e u v ev od lo hi k f with
  | zero =>
    simp only [front.eq_1] at ok
    obtain ⟨j,_,endp⟩ := ok.first.some
    exact ok.second.finish want left right gl hr bar score endp
  | succ n ih =>
    simp only [front.eq_2,worker_first,worker_parity] at ok
    by_cases endp : (l ||| r == 0) = true
    · simp only [ite_eq_left endp] at ok
      exact ok.finish want left right gl hr bar score endp
    have high := score.plenty want.free left right want.high
    simp only [ite_eq_right endp,ite_eq_right high] at ok
    generalize next (l ||| r) = z at ok
    by_cases fail : (!small z) = true
    · simp only [ite_eq_left fail] at ok
      exact False.elim ok.impossible
    have hd := small_checked fail
    simp only [ite_eq_right fail] at ok
    by_cases atR : (r &&& flag z != 0) = true
    · simp only [ite_eq_left atR] at ok
      by_cases mem : At s p true z.toNat
      · have price := goal_r hd mem
        exact ih (left.across_arm gl.far want.free hd mem)
          (take_first want.free hd mem right left.selected er)
          cl (er.grow hd mem) gl (hr.grow hd mem)
          (alt.update (sr_lt hd) price) (bar.update alt want.free (sr_lt hd) price)
          (score.bump (sr_lt hd) (add_r _ _ _ hd)) (add_cnt depth) (ok.first.accepted depth)
      · exact ih left (right.drop hd mem) cl er gl hr alt bar score.less (by omega) ok.second
    simp only [ite_eq_right atR] at ok
    by_cases atL : (l &&& flag z != 0) = true
    · simp only [ite_eq_left atL] at ok
      by_cases mem : At s p false z.toNat
      · have price := goal_l hd mem
        exact ih (take_first want.free hd mem left right.selected cl)
          (right.across_arm hr.far want.free hd mem)
          (cl.grow hd mem) er (gl.grow hd mem) hr
          (alt.update (sl_lt hd) price) (bar.update alt want.free (sl_lt hd) price)
          (score.bump (sl_lt hd) (add_l _ _ _ hd)) (add_cnt depth) (ok.first.accepted depth)
      · exact ih (left.drop hd mem) right cl er gl hr alt bar score.less (by omega) ok.second
    · simp only [ite_eq_right atL] at ok
      exact False.elim ok.impossible

theorem coverage (all : complete) : Mask.covers Small.values 5980 Small.masks := by
  apply suffices_oriented
  intro s p want
  have ok := workers_begin all p
  simp only [run,worker_parity] at ok
  have empty {i} (h : Lit 0 i) : False := lit_zero i h
  have score : Total p 86 0 0 0 := ⟨Nat.le_of_eq (empty_cost _),by decide⟩
  exact front_ok want (start_l _ _) (start_r _ _)
    (fun _ h => False.elim (empty h)) (fun _ h => False.elim (empty h))
    (fun _ h => False.elim (empty h)) (fun _ h => False.elim (empty h))
    ⟨fun _ h => False.elim (empty h), fun _ h => False.elim (empty h)⟩
    ⟨fun _ _ h => False.elim (empty h), fun _ _ h => False.elim (empty h)⟩
    score (by decide) ok

open Census (atLeast atMost)

theorem upper_bound (all : complete) : atMost Small.values 5980 728 := by
  have result := (Census.cover_iff_upper (Census.checked_family Small.inspect_ok)).mp (coverage all)
  rw [Small.size] at result
  exact result

theorem no_extra (all : complete) : ¬ atLeast Small.values 5980 729 := by
  rintro ⟨xs,valid,card⟩
  have le := upper_bound all xs valid
  omega

theorem classify_all (all : complete) : ∀ n : Nat, feasible n ↔ n < 171 :=
  Small.by_count.2 (upper_bound all)

theorem certification :
    complete →
      Mask.covers Small.values 5980 Small.masks ∧
      atLeast Small.values 5980 728 ∧ atMost Small.values 5980 728 ∧
      (¬ atLeast Small.values 5980 729) ∧ (∀ n : Nat, feasible n ↔ n < 171) := by
  intro h
  exact ⟨coverage h,Small.by_count.1,upper_bound h,no_extra h,classify_all h⟩

end MathProof.W53.Engine
