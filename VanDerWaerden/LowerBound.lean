import VanDerWaerden.Definitions
import MathProof.W53Finite

namespace VanDerWaerden
open MathProof.W53

/-- On 1,...,n the three sites are a, a+d, a+2*d, with a and d positive.
    In the reverse direction the common difference is j.val - i.val.
    The original progressions lemma proves both translations, including bounds. -/
theorem oneBased_iff (n : Nat) (s : Nat → Fin 5) :
    (¬ HasMono3 (fun i : Fin n => s (i.val + 1))) ↔ Free n s :=
  let shift := Finite.progressions (n := n) s (fun x y z => x = y → y ≠ z)
  ⟨fun avoid => shift.mp fun i j k ij jk ap xy yz => avoid ⟨i, j, k, ij, jk, ap, xy, yz⟩,
   fun free ⟨i, j, k, ij, jk, ap, xy, yz⟩ => shift.mpr free i j k ij jk ap xy yz⟩

/-- This also covers every finite coloring, since Finite.back extends a
    coloring to Nat and restricts it back without changing any position. -/
theorem P_iff_not_feasible (n : Nat) : P n ↔ ¬ feasible n :=
  Finite.forced_iff n

/-- Read two periods of the original 85-digit base-five word. -/
def witness (i : Fin 170) : Fin 5 := seed (i.val + 1)

theorem witness_avoids : ¬ HasMono3 witness :=
  (oneBased_iff 170 seed).mpr (passes_free seedPasses)

theorem lowerBound : ∃ c : Fin 170 → Fin 5, ¬ HasMono3 c :=
  ⟨witness, witness_avoids⟩

end VanDerWaerden
