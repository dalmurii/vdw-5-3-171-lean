import VanDerWaerden.LowerBound
import MathProof.W53Coverage

namespace VanDerWaerden
open MathProof.W53

/-- The only computation premise is success of the 512 specified batches.
    Coverage and the checked pair inequality exclude a 171-position coloring. -/
theorem upperBound_of_complete (checks : Engine.complete) : P 171 :=
  (P_iff_not_feasible 171).mpr
    (Mask.impossible Small.values 5980 Small.masks (Engine.coverage checks) Small.check_ok)

/-- A witness at 170 and restriction of colorings suffice for both directions. -/
theorem threshold_of_upperBound (upper : P 171) : ∀ n : Nat, P n ↔ 171 ≤ n :=
  fun _ =>
    ⟨fun hn => Nat.le_of_not_lt fun h =>
        lowerBound.elim fun c avoid => avoid (monotone (Nat.le_of_lt_succ h) hn c),
     fun h => monotone h upper⟩

theorem threshold_of_complete (checks : Engine.complete) : ∀ n : Nat, P n ↔ 171 ≤ n :=
  threshold_of_upperBound (upperBound_of_complete checks)

end VanDerWaerden
