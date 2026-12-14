import MathProof.W53Compact
import VanDerWaerden.Definitions
import Std.Tactic.BVDecide.LRAT
import Init.Data.BitVec.Bitblast

namespace W53Bridge
open MathProof.W53
set_option Elab.async false

inductive V
  | site (i : Nat)
  | sum (i : Nat) (b : Fin 16)
  | car (i : Nat) (b : Fin 17)

abbrev Clause := List (V × Bool)
abbrev Rows := List Clause

def Holds (a : V → Bool) (cs : Rows) : Prop :=
  ∀ c ∈ cs, ∃ l ∈ c, a l.1 = l.2

def Agrees (a : V → Bool) (s : Sites) : Prop :=
  ∀ i, a (.site i) = s (i+1)

theorem holds_append {a : V → Bool} {x y : Rows} :
    Holds a (x ++ y) ↔ Holds a x ∧ Holds a y := by
  simp [Holds, List.mem_append, or_imp, forall_and]

end W53Bridge
