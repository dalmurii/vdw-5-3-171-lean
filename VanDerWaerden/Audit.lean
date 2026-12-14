import VanDerWaerden.Reference
import VanDerWaerden.Main

/- Direct elaboration against a separately compiled, Init-only reference.
   The log-producing auditor imports this module from a clean build. -/
namespace VanDerWaerden.Audit

theorem sameProgression {n : Nat} (c : Fin n → Fin 5) :
    VanDerWaerden.HasMono3 c ↔ W53Reference.HasMono3 c := Iff.rfl

theorem samePredicate (n : Nat) :
    VanDerWaerden.P n ↔ W53Reference.P n := Iff.rfl

theorem sameFree (n : Nat) (s : Nat → Fin 5) :
    (¬ W53Reference.HasMono3 (fun i : Fin n => s (i.val + 1))) ↔
    (∀ a d : Nat, 0 < a → 0 < d → a + 2*d ≤ n →
     s a = s (a+d) → s (a+d) ≠ s (a+2*d)) :=
  VanDerWaerden.oneBased_iff n s

theorem lower : W53Reference.Lower := VanDerWaerden.lowerBound
theorem monotonicity : W53Reference.Monotonicity := @VanDerWaerden.monotone

theorem assumingBatches :
    (∀ j : Nat, j < 512 → MathProof.W53.Engine.batch j = true) →
      W53Reference.Statement :=
  VanDerWaerden.threshold_of_complete

theorem upper : W53Reference.Upper := VanDerWaerden.upperBound
theorem solution : W53Reference.Statement := VanDerWaerden.threshold

/-- No project-specific predicates or assumptions appear in this type. -/
theorem literal :
    ∀ n : Nat, (∀ c : Fin n → Fin 5, ∃ i j k : Fin n,
      i.val < j.val ∧ j.val < k.val ∧ i.val + k.val = 2 * j.val ∧
      c i = c j ∧ c j = c k) ↔ 171 ≤ n :=
  VanDerWaerden.threshold

end VanDerWaerden.Audit
