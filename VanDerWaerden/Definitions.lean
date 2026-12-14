import Init

namespace VanDerWaerden

/-- A positive-step three-term progression of a single color.
    All index arithmetic is in Nat. -/
def HasMono3 {n : Nat} (c : Fin n → Fin 5) : Prop :=
  ∃ i j k : Fin n,
    i.val < j.val ∧ j.val < k.val ∧ i.val + k.val = 2 * j.val ∧
    c i = c j ∧ c j = c k

/-- All functions are allowed, including those that omit some of the five colors. -/
def P (n : Nat) : Prop := ∀ c : Fin n → Fin 5, HasMono3 c

/-- Restrict a coloring to the first m positions and retain its three indices. -/
theorem monotone {m n : Nat} (h : m ≤ n) (hm : P m) : P n :=
  fun c =>
    let includeIndex := Fin.castLE h
    match hm (fun i => c (includeIndex i)) with
    | ⟨i, j, k, good⟩ => ⟨includeIndex i, includeIndex j, includeIndex k, good⟩

end VanDerWaerden
