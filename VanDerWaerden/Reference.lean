import Init

/- This specification has no dependency on the search or the solution.
   Position i denotes the integer i.val + 1. All arithmetic below is in Nat. -/
namespace W53Reference

def HasMono3 {n : Nat} (c : Fin n → Fin 5) : Prop :=
  ∃ i j k : Fin n,
    i.val < j.val ∧ j.val < k.val ∧
    i.val + k.val = 2 * j.val ∧
    c i = c j ∧ c j = c k

def P (n : Nat) : Prop :=
  ∀ c : Fin n → Fin 5, HasMono3 c

def Lower : Prop := ∃ c : Fin 170 → Fin 5, ¬ HasMono3 c
def Upper : Prop := P 171
def Monotonicity : Prop := ∀ {m n : Nat}, m ≤ n → P m → P n
def Statement : Prop := ∀ n : Nat, P n ↔ 171 ≤ n

end W53Reference
