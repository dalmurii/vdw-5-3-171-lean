import BridgeWeight

namespace W53Bridge
set_option Elab.async false

private theorem stage_carry_zero {i v : Nat} {a : V → Bool}
    (ha : Holds a (stage i v)) : a (.car i 0) = false := by
  obtain ⟨l, hl, h⟩ := ha _ (List.mem_cons_self)
  obtain rfl := List.mem_singleton.mp hl
  exact h

private theorem stage_gate {i v : Nat} {a : V → Bool}
    (ha : Holds a (stage i v)) (b : Fin 16) (x y z : Bool) :
    Holds a (gate i v b x y z) := by
  have mem (t : Bool) : t ∈ [false, true] := by cases t <;> simp
  intro c hc
  apply ha
  exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr ⟨b, List.mem_finRange b,
    List.mem_flatMap.mpr ⟨x, mem x, List.mem_flatMap.mpr ⟨y, mem y,
    List.mem_flatMap.mpr ⟨z, mem z, hc⟩⟩⟩⟩))

private theorem read_output {a : V → Bool} {p q r u : V} {t : Bool}
    (h : ∃ l ∈ [(p,!(a p)), (q,!(a q)), (r,!(a r)), (u,t)], a l.1 = l.2) :
    a u = t := by
  simpa [or_and_right, exists_or] using h

/-- Specializing the truth table to the assignment makes all three guards false. -/
private theorem stage_outputs {i v : Nat} {a : V → Bool}
    (ha : Holds a (stage i v)) (b : Fin 16) :
    let t := (piece v (a (.site i))).getLsbD b.val
    let y := a (.sum (i+1) b)
    let z := a (.car i b.castSucc)
    a (.sum i b) = (t ^^ (y ^^ z)) ∧ a (.car i b.succ) = t.atLeastTwo y z := by
  have g := stage_gate ha b (a (.site i)) (a (.sum (i+1) b)) (a (.car i b.castSucc))
  simp only [gate, List.cons_append, List.nil_append] at g
  exact ⟨read_output (g _ List.mem_cons_self),
    read_output (g _ (List.mem_cons.mpr (.inr (List.mem_singleton_self _))))⟩

theorem stage_unique {i v : Nat} {a a' : V → Bool}
    (ha : Holds a (stage i v)) (ha' : Holds a' (stage i v))
    (hs : a (.site i) = a' (.site i))
    (hn : ∀ b : Fin 16, a (.sum (i+1) b) = a' (.sum (i+1) b)) :
    ∀ b : Fin 16, a (.sum i b) = a' (.sum i b) := by
  have carry : ∀ k : Nat, ∀ hk : k < 17, a (.car i ⟨k,hk⟩) = a' (.car i ⟨k,hk⟩) := by
    intro k
    induction k with
    | zero => exact fun _ => (stage_carry_zero ha).trans (stage_carry_zero ha').symm
    | succ k ih =>
      intro hk
      let b : Fin 16 := ⟨k, by omega⟩
      have prev : a (.car i b.castSucc) = a' (.car i b.castSucc) := ih (by omega)
      change a (.car i b.succ) = a' (.car i b.succ)
      rw [(stage_outputs ha b).2, (stage_outputs ha' b).2, hs, hn b, prev]
  intro b
  have prev : a (.car i b.castSucc) = a' (.car i b.castSucc) := carry _ _
  rw [(stage_outputs ha b).1, (stage_outputs ha' b).1, hs, hn b, prev]

#print axioms W53Bridge.stage_unique
end W53Bridge
