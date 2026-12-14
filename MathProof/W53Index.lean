module
public import MathProof.W53Engine
public import MathProof.W53Blocks
import all MathProof.W53Engine
import all MathProof.W53Blocks
import all MathProof.W53Mask
import all MathProof.W53Compact

/-!
# Tables calculated from the weights and the arithmetic progressions

The search uses a direct-address bound for each of five disjoint blocks.
Each table is built from smaller indices in ascending order. A suggestion
is used only when it passes the progression test on the actual cell.
-/

public section
namespace MathProof.W53.Engine
open Blocks Block

set_option Elab.async false

abbrev Hit (r : Bool) (b : Block) (m : Nat) (z : Nat × Nat) :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1 + 2*z.2 ≤ 171 ∧
    cell r b m z.1 = true ∧ cell r b m (z.1+z.2) = true ∧ cell r b m (z.1+2*z.2) = true

def triples (r : Bool) (b : Block) : List (Nat × Nat) :=
  ((List.range 171).flatMap fun i =>
    (List.range 85).map fun d => (i+1,d+1)).filter fun z =>
      decide (Hit r b (2^width b - 1) z)

def load (a : ByteArray) (m : Nat) := (get2 a (word m)).toNat

def write (a : ByteArray) (score : Nat) : ByteArray :=
  (a.push score.toUInt8).push ((score / 256).toUInt8)

def update (r : Bool) (b : Block) (a : ByteArray) (m : Nat) (z : Nat × Nat) : ByteArray :=
  write a (if Hit r b m z then
      max (load a (erase m z.1))
        (max (load a (erase m (z.1+z.2))) (load a (erase m (z.1+2*z.2))))
    else Mask.mass Small.values (cell r b m))

def patterns (r : Bool) (b : Block) : List (Nat × Nat × Nat) :=
  let tripleKey := fun (i : Nat) => (2 : Nat) ^ slot ((i-1)/2)
  (triples r b).map fun z =>
    (tripleKey z.1 ||| tripleKey (z.1+z.2) ||| tripleKey (z.1+2*z.2), z)

def hint (rows : List (Nat × Nat × Nat)) (m : Nat) :=
  ((rows.find? fun p => p.1 &&& m == p.1).getD (0,0,0)).2

def fill (r : Bool) (b : Block) (suggest : Nat → Nat × Nat) (n : Nat) : ByteArray :=
  (List.range n).foldl (fun a m => update r b a m (suggest m))
    (ByteArray.emptyWithCapacity (2 * 2^width b))

def packed (r : Bool) (b : Block) := fill r b (hint (patterns r b)) (2^width b)

def prices (r : Bool) :=
  ((List.range 86).map fun j => Small.values[2*j + (ix r).toNat]?.getD 0).toArray

def bank (r : Bool) : Bank :=
  ⟨prices r, packed r mid, packed r leftNear, packed r leftFar,
    packed r rightNear, packed r rightFar⟩

def firstBank := bank false
def secondBank := bank true

def request (r : Bool) (parts job : Nat) : Run :=
  ⟨r,if r then secondBank else firstBank,if r then firstBank else secondBank,
    Small.masks, word parts, word job⟩

@[noinline] def trial (r : Bool) (parts job : Nat) : Bool :=
  run (request r parts job)

def batch (n : Nat) : Bool := trial (n%2 == 1) 256 (n/2)

def complete : Prop := ∀ n : Nat, n < 512 → batch n = true

end MathProof.W53.Engine
