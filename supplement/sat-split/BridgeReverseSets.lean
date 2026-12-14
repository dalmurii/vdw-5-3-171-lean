import BridgeSets

namespace W53Bridge
open MathProof.W53
set_option Elab.async false

/-- Each admissible one-based progression has its corresponding clause. -/
private theorem triple_mem {i k : Nat} (bound : i+1+2*(k+1) ≤ 171) :
    [(.site i, false), (.site (i+(k+1)), false), (.site (i+2*(k+1)), false)] ∈ triples :=
  List.mem_flatMap.mpr ⟨k, List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩⟩

theorem free_of_triples {a : V → Bool} {s : Sites} (hs : Agrees a s)
    (ht : Holds a triples) : freeSet s
  | 0, _, ha, _, _, _, _ => False.elim (Nat.lt_irrefl 0 ha)
  | _, 0, _, hd, _, _, _ => False.elim (Nat.lt_irrefl 0 hd)
  | i+1, k+1, _, _, bound, left, mid => by
    simpa [hs _, Nat.add_right_comm i (k+1) 1, Nat.add_right_comm i (2*(k+1)) 1, left, mid] using ht _ (triple_mem bound)

theorem missing_of_exclude {a : V → Bool} {s : Sites} {xs : List Nat} (hs : Agrees a s)
    (he : Holds a (exclude xs)) : ¬ ∃ x ∈ xs, Mask.representsMask s x :=
  fun ⟨x, hx, rep⟩ =>
    let c : Clause := (List.range 171).map fun i => (V.site i, !x.testBit i)
    let ⟨l, hl, hit⟩ := he c (List.mem_map.mpr ⟨x, hx, rfl⟩)
    match l, List.mem_map.mp hl with
    | _, ⟨i, hi, rfl⟩ =>
      have same : x.testBit i = s (i+1) :=
        Bool.eq_iff_iff.mpr ((rep i).trans (and_iff_right (List.mem_range.mp hi)))
      (Bool.not_eq_self (x.testBit i)).mp (hit.symm.trans ((hs i).trans same.symm))

#print axioms W53Bridge.free_of_triples
#print axioms W53Bridge.missing_of_exclude
end W53Bridge
