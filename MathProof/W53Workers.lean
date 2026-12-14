module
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
# Proof of coverage at the job boundary
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

variable {p : Bool} {a b k d : W} {n : Nat} {F G : Nat → Bool}

def worker (p : Bool) (j : Nat) : Run :=
  ⟨p,bank p,bank (!p),Small.masks,256,word j⟩

theorem request_worker (p : Bool) (j : Nat) : request p 256 j = worker p j := by
  cases p <;> rfl

theorem worker_parity (p : Bool) (j : Nat) : (worker p j).axis = p := by unfold worker; rfl
theorem worker_first (p : Bool) (j : Nat) : (worker p j).first = bank p := by unfold worker; rfl

def Ready (k : W) (f : Nat → Bool) : Prop :=
  (∀ j, j < 256 → f j = true) ∨ (4 < k.toNat ∧ ∃ j, j < 256 ∧ f j = true)

theorem Ready.some (h : Ready k F) : ∃ j, j < 256 ∧ F j = true := by
  rcases h with all|one
  · exact ⟨0,by decide,all 0 (by decide)⟩
  · exact one.2

theorem Ready.mono (h : Ready k F) (imp : ∀ i, F i = true → G i = true) : Ready k G := by
  rcases h with all|⟨gt,j,hj,h⟩
  · exact .inl (fun j hj => imp _ (all j hj))
  · exact .inr ⟨gt,j,hj,imp _ h⟩

theorem Ready.second (h : Ready k (fun j => F j && G j)) : Ready k G :=
  h.mono fun _ eq => ((Bool.and_eq_true _ _).mp eq).2

theorem Ready.first (h : Ready k (fun j => F j && G j)) : Ready k F :=
  h.mono fun _ eq => ((Bool.and_eq_true _ _).mp eq).1

theorem assign_one (p : Bool) (a b k : W) :
    ∃ j, j < 256 ∧ accepts (worker p j) k a b = true := by
  let z := mixing a b &&& (255 : W)
  have bound : z.toNat < 256 := by
    unfold z
    rw [UInt64.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  have eq : word z.toNat = z := UInt64.toNat_inj.mp (word_nat (by omega))
  refine ⟨z.toNat,bound,?_⟩
  apply (Bool.or_eq_true _ _).mpr
  right
  unfold worker
  apply beq_iff_eq.mpr
  change (mixing a b &&& ((256:W)-1)) = word z.toNat
  rw [show ((256:W)-1) = 255 by decide]
  exact eq.symm

theorem add_cnt (h : k.toNat+n.succ ≤ 86) : (k+1).toNat+n ≤ 86 := by
  rw [add_nat (by simp only [UInt64.reduceToNat];omega),show (1:W).toNat = 1 by rfl]
  omega

theorem Ready.accepted (h : Ready k (fun j => !accepts (worker p j) k a b || F j))
    (hk : k.toNat+n.succ ≤ 86) : Ready (k+1) F := by
  have use (j : Nat) (f : (!accepts (worker p j) k a b || F j) = true)
      (yes : accepts (worker p j) k a b = true) : F j = true := by
    simpa only [yes,Bool.not_true,Bool.false_or] using f
  by_cases he : k = 4
  · subst k
    obtain ⟨j,hj,hit⟩ := assign_one p a b 4
    rcases h with all|⟨gt,_⟩
    · exact .inr ⟨by decide,j,hj,use j (all j hj) hit⟩
    · exact False.elim ((by decide : ¬ 4 < (4:W).toNat) gt)
  have yes (j : Nat) : accepts (worker p j) k a b = true := by
    simp [accepts,he]
  rcases h with all|⟨gt,j,hj,one⟩
  · exact .inl (fun j hj => use _ (all j hj) (yes j))
  · refine .inr ⟨?_,j,hj,use j one (yes j)⟩
    rw [add_nat (by simp only [UInt64.reduceToNat];omega),show (1:W).toNat = 1 by rfl]
    omega

theorem workers_begin (all : complete) (p : Bool) :
    Ready 0 (fun j => run (worker p j)) := by
  left
  intro j hj
  let k := 2*j+(ix p).toNat
  have le := ix_small p
  have ready := all k (by unfold k; omega)
  have hp : (k%2 == 1) = p := by
    unfold k
    cases p <;> simp [ix] <;> omega
  have hd : k/2 = j := by unfold k; omega
  rw [batch,trial,hp,hd,request_worker] at ready
  exact ready

theorem Ready.finish {s l r u v lo hi f}
    (h : Ready k (fun j => endFirst (worker p j) a b u v lo hi f)) (want : Demand s p)
    (left : Track s p false l a) (right : Track s p true r b)
    (gl : Packed s p false u) (hr : Packed s p true v)
    (bar : Barred s p lo hi) (score : Total p n a b f)
    (endp : (l ||| r == 0) = true) : BothWays s := by
  obtain ⟨j,_,ok⟩ := h.some
  exact end_ok (ctx := worker p j) rfl rfl want left right gl hr bar score endp ok

theorem Ready.impossible (h : Ready k (fun _ => false)) : False := by
  obtain ⟨_,_,no⟩ := h.some
  exact Bool.false_ne_true no

theorem take_first {s side l c}
    (free : freeSet s) (hd : d.toNat < 43)
    (atD : At s p side d.toNat)
    (w : Track s p side l a) (other : Support s p (!side) b)
    (rev : Rev s p side c) :
    Track s p side ((l ^^^ flag d) &&& ~~~nearBan d c b) (a ||| flag d) := by
  apply w.take hd atD
  exact fun _ hi ne atI => avoid_near free hd hi ne atD atI rev other

theorem goal_r {s : Sites} (hd : d.toNat < 43) (mem : At s p true d.toNat) :
    Goal s (locate p ((43:W)+d).toNat) := by
  rw [show (43:W)+d = cell true d by rfl,cell_eq true hd]
  exact mem

theorem goal_l {s : Sites} (hd : d.toNat < 43) (mem : At s p false d.toNat) :
    Goal s (locate p ((42:W)-d).toNat) := by
  rw [show (42:W)-d = cell false d by rfl,cell_eq false hd]
  exact mem

end MathProof.W53.Engine
