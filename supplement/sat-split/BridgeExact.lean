import BridgeDecode
import BridgeReverseGate

namespace W53Bridge
open MathProof.W53 Mask
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

theorem all_sums {a : V → Bool} {w : List Nat} {s : Sites}
    (h : Holds a (scores w)) (agree : Agrees a s) :
    ∀ k i : Nat, i+k = w.length →
    ∀ b : Fin 16, a (.sum i b) = model w s (.sum i b) := by
  intro k
  induction k with
  | zero =>
    intro i hi
    rw [Nat.add_zero] at hi
    exact hi.symm ▸ end_sum (s:=s) h
  | succ k ih =>
    intro i hi
    have lt : i < w.length := by omega
    exact stage_unique (stage_mem h i lt) (stage_ok w s lt) (agree i)
      (ih (i+1) (by omega))

theorem high_of_scores {a : V → Bool} {s : Sites}
    (h : Holds a (scores Small.values)) (agree : Agrees a s) :
    5980 < mass Small.values s := by
  have fin := (holds_append.mp h).2
  have bit : a (.sum 0 15) = true := singleton_lit (fin _ (List.mem_singleton_self _))
  rw [all_sums h agree Small.values.length 0 (Nat.zero_add _) 15] at bit
  change (rest Small.values s 0).getLsbD 15 = true at bit
  apply high_of_top
  simpa only [rest, List.drop_zero, mass] using bit

theorem decode_sat (f : Nat → Bool) (hit : query.eval f = true) :
    Census.atLeast Small.values 5980 729 := by
  let a := fun v => f (varId v)
  have hc : Holds a (rows Small.masks) := (eval_toCNF_iff _ _).mp hit
  obtain ⟨front,weight⟩ := holds_append.mp hc
  obtain ⟨t,e⟩ := holds_append.mp front
  have hs := unpack_ok a
  exact next_mask _ (free_of_triples hs t) (missing_of_exclude hs e) (high_of_scores weight hs)

theorem exact_reduction :
    Census.atLeast Small.values 5980 729 ↔ ∃ f, query.eval f = true :=
  ⟨sat_of_729,fun ⟨f,hf⟩ => decode_sat f hf⟩

theorem exact_unsat :
    (¬ Census.atLeast Small.values 5980 729) ↔ query.Unsat :=
  ⟨fun h f => Bool.eq_false_iff.mpr fun hf => h (decode_sat f hf),no729_of_unsat⟩

#print axioms W53Bridge.exact_reduction
#print axioms W53Bridge.exact_unsat

end W53Bridge
