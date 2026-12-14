import MathProof.W53Index

/- Negative control. Remove one of the actual 728 sets.
   This file has no role in the upper bound. -/
namespace MathProof.W53.Compiled
open Engine

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

def omitted : Nat := 0x100a0218440460308014a00430188088610140200

theorem missing_rejected :
    run { request true 256 38 with book := Small.masks.erase omitted } = false := by
  decide +native

#print axioms missing_rejected

end MathProof.W53.Compiled
