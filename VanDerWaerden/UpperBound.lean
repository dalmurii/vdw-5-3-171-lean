import VanDerWaerden.Conditional
import End

namespace VanDerWaerden

/-- Closed upper bound. Compiled.all_checked joins 512 native evaluations. -/
theorem upperBound : P 171 :=
  upperBound_of_complete MathProof.W53.Compiled.all_checked

end VanDerWaerden
