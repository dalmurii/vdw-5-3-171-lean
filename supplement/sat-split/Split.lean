import BridgeExact
import Std.Sat.CNF.Unit

namespace W53Bridge
open MathProof.W53 Std.Sat Std.Tactic.BVDecide.LRAT
set_option Elab.async false

/-- Each node splits on a zero-based variable in the current formula.
    Leaf certificates must include the ancestor unit clauses in that order. -/
inductive Tree where
  | leaf (cert : Array IntAction)
  | branch (v : Nat) (lo hi : Tree)

def Accepted (q : CNF Nat) : Tree → Prop
  | .leaf cert => check cert q = true
  | .branch v lo hi =>
    Accepted (q.add (.unit v false)) lo ∧ Accepted (q.add (.unit v true)) hi

theorem split_sound (q : CNF Nat) (v : Nat)
    (lo : (q.add (.unit v false)).Unsat) (hi : (q.add (.unit v true)).Unsat) :
    q.Unsat := by
  intro f
  cases h : f v with
  | false => simpa [h] using lo f
  | true => simpa [h] using hi f

theorem accepted_sound {q : CNF Nat} {t : Tree} (h : Accepted q t) : q.Unsat := by
  induction t generalizing q with
  | leaf p => exact check_sound p q h
  | branch v lo hi ihl ihr =>
    rw [Accepted] at h
    exact split_sound q v (ihl h.1) (ihr h.2)

theorem conclude {t : Tree} (allLeaves : Accepted query t) :
    (¬ Census.atLeast Small.values 5980 729) ∧
    (∀ n : Nat, VanDerWaerden.P n ↔ 171 ≤ n) :=
  let hu := accepted_sound allLeaves
  ⟨no729_of_unsat hu,threshold_of_unsat hu⟩

#print axioms W53Bridge.conclude
end W53Bridge
