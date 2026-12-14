import BridgeBase

namespace W53Bridge
open MathProof.W53
set_option Elab.async false

/-- Increasing common difference, then increasing zero-based start. -/
def triples : Rows :=
  (List.range 85).flatMap fun k =>
    let d := k+1
    (List.range (171 - 2*d)).map fun i =>
      [(.site i, false), (.site (i+d), false), (.site (i+2*d), false)]

/-- One full mismatch clause per mask, least significant bit first. -/
def exclude (xs : List Nat) : Rows :=
  xs.map fun x =>
    (List.range 171).map fun i => (V.site i, !x.testBit i)

theorem exclude_ok {a : V → Bool} {s : Sites} {xs : List Nat} (hs : Agrees a s)
    (hm : ¬ ∃ x ∈ xs, Mask.representsMask s x) (hr : ∀ x ∈ xs, x < 2^171) :
    Holds a (exclude xs) :=
  fun c hc =>
    match c, List.mem_map.mp hc with
    | _, ⟨x, hx, rfl⟩ =>
      Classical.byContradiction fun failed =>
        have eq (i : Nat) (hi : i < 171) : s (i+1) = x.testBit i :=
          Classical.byContradiction fun ne =>
            failed ⟨(.site i, !x.testBit i),
              List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩,
              (hs i).trans (Bool.eq_not_of_ne ne)⟩
        hm ⟨x, hx, fun i =>
          ⟨fun bit =>
            let hi := ((Census.decode_spec (hr x hx) i).mp bit).1
            ⟨hi, (eq i hi).trans bit⟩,
           fun h => (eq i h.1).symm.trans h.2⟩⟩

theorem triples_ok {a : V → Bool} {s : Sites} (hs : Agrees a s) (hf : freeSet s) :
    Holds a triples :=
  fun c hc =>
    match List.mem_flatMap.mp hc with
    | ⟨k, _, hk⟩ =>
      match c, List.mem_map.mp hk with
      | _, ⟨i, hi, rfl⟩ =>
        let d := k+1
        if h₁ : s (i+1) = true then
          if h₂ : s (i+1+d) = true then
            have bound : i+1+2*d ≤ 171 :=
              Nat.succ_add i (2*d) ▸ Nat.succ_le_of_lt
                (Nat.add_lt_of_lt_sub (List.mem_range.mp hi))
            have last := hf (i+1) d (Nat.succ_pos _) (Nat.succ_pos _) bound h₁ h₂
            ⟨(.site (i+2*d), false), by simp [d],
              (hs _).trans ((congrArg s (Nat.add_right_comm i (2*d) 1)).trans last)⟩
          else
            ⟨(.site (i+d), false), by simp [d],
              (hs _).trans ((congrArg s (Nat.add_right_comm i d 1)).trans
                (Bool.eq_false_iff.mpr h₂))⟩
        else
          ⟨(.site i, false), by simp, (hs i).trans (Bool.eq_false_iff.mpr h₁)⟩

#print axioms W53Bridge.exclude_ok
#print axioms W53Bridge.triples_ok
end W53Bridge
