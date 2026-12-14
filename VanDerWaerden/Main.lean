import VanDerWaerden.UpperBound

namespace VanDerWaerden

/-- The least interval length that forces a monochromatic three-term
    progression with five colors is 171. This uses the native upper bound. -/
theorem threshold : ∀ n : Nat, P n ↔ 171 ≤ n :=
  threshold_of_upperBound upperBound

end VanDerWaerden
