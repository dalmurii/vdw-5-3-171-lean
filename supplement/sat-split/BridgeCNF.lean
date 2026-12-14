import BridgeBase

namespace W53Bridge
set_option Elab.async false

/-- Zero-based SAT variable indices. Each row reserves forty indices. -/
def varId : V → Nat
  | .site i => 40*i
  | .sum i b => 40*i + 1 + b.val
  | .car i b => 40*i + 17 + b.val

/-- The unused offsets 34 through 39 may be assigned arbitrarily. -/
def decodeVar (n : Nat) : V :=
  if n % 40 = 0 then .site (n / 40)
  else if h : n % 40 < 17 then .sum (n / 40) ⟨n % 40 - 1, by omega⟩
  else if h : n % 40 < 34 then .car (n / 40) ⟨n % 40 - 17, by omega⟩
  else .site (n / 40)

@[simp] theorem decode_varId (v : V) : decodeVar (varId v) = v := by
  cases v with
  | site i => simp [varId, decodeVar]
  | sum i b =>
    rw [varId, decodeVar]
    rw [ite_eq_right (by omega), dite_eq_left (by omega), V.sum.injEq]
    exact ⟨by omega, Fin.ext (by dsimp; omega)⟩
  | car i b =>
    rw [varId, decodeVar]
    rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega), V.car.injEq]
    exact ⟨by omega, Fin.ext (by dsimp; omega)⟩

theorem varId_injective {x y : V} (h : varId x = varId y) : x = y := by
  simpa using congrArg decodeVar h

def toClause (c : Clause) : Std.Sat.CNF.Clause Nat :=
  .ofLiterals (c.map fun l => (varId l.1, l.2))

def toCNF (cs : Rows) : Std.Sat.CNF Nat :=
  ⟨(cs.map toClause).toArray⟩

theorem eval_toCNF_iff (cs : Rows) (f : Nat → Bool) :
    (toCNF cs).eval f = true ↔ Holds (fun v => f (varId v)) cs := by
  simp [toCNF, Std.Sat.CNF.eval,
    toClause, Std.Sat.CNF.Clause.eval, List.any_eq_true, Holds]

theorem toCNF_sat {a : V → Bool} {cs : Rows} (h : Holds a cs) :
    ∃ f, (toCNF cs).eval f = true := by
  refine ⟨fun n => a (decodeVar n), (eval_toCNF_iff _ _).mpr ?_⟩
  simpa using h

#print axioms W53Bridge.toCNF_sat
end W53Bridge
