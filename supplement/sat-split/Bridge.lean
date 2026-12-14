import BridgeWeight
import BridgeCNF
import BridgeSets

/- Direct missing-mask question. No call to the batched search.
   The certificate argument in the final two implications is still open. -/
namespace W53Bridge
open MathProof.W53 Mask Std.Sat Std.Tactic.BVDecide.LRAT
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

def rows (xs : List Nat) : Rows :=
  triples ++ exclude xs ++ scores Small.values

def query : CNF Nat := toCNF (rows Small.masks)

theorem mask_range : ∀ x ∈ Small.masks, x < 2^171 := by
  intro x hx
  have all := (Bool.and_eq_true _ _).mp Small.inspect_ok
  have row := List.all_eq_true.mp all.2 x hx
  exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp row).1).1

theorem missing_sat (s : Sites) (hf : freeSet s) (h : 5980 < mass Small.values s)
    (hm : ¬ ∃ x ∈ Small.masks, representsMask s x) :
    ∃ f, query.eval f = true :=
  have hs : Agrees (model Small.values s) s := fun _ => rfl
  toCNF_sat (holds_append.mpr ⟨holds_append.mpr
    ⟨triples_ok hs hf,exclude_ok hs hm mask_range⟩,scores_ok s h⟩)

theorem cover_of_unsat (hu : query.Unsat) : covers Small.values 5980 Small.masks :=
  fun s hf h => Classical.byContradiction fun hm =>
    let ⟨f,hit⟩ := missing_sat s hf h hm
    Bool.false_ne_true ((hu f).symm.trans hit)

theorem upper_of_unsat (hu : query.Unsat) : Census.atMost Small.values 5980 728 := by
  have bound := (Census.cover_iff_upper (Census.checked_family Small.inspect_ok)).mp
    (cover_of_unsat hu)
  rw [Small.size] at bound
  exact bound

theorem no729_of_unsat (hu : query.Unsat) : ¬ Census.atLeast Small.values 5980 729 := by
  rintro ⟨xs,hx,hlen⟩
  have bound := upper_of_unsat hu xs hx
  omega

theorem sat_of_729 (h : Census.atLeast Small.values 5980 729) :
    ∃ f, query.eval f = true :=
  Classical.byContradiction fun hn =>
    no729_of_unsat (fun f => Bool.eq_false_iff.mpr fun h₁ => hn ⟨f,h₁⟩) h

/-- Translate between zero-based indices and the positive sites of Free. -/
theorem forced (n : Nat) : VanDerWaerden.P n ↔ ¬ feasible n := by
  constructor
  · rintro hp ⟨s,fs⟩
    obtain ⟨i,j,k,ij,jk,mid,left,right⟩ := hp (fun i => s (i.val+1))
    have h := fs (i.val+1) (j.val-i.val) (by omega) (by omega) (by omega)
    rw [show i.val+1+(j.val-i.val)=j.val+1 by omega,
        show i.val+1+2*(j.val-i.val)=k.val+1 by omega] at h
    exact h left right
  · intro no c
    apply Classical.byContradiction
    intro bad
    let s : Nat → Fin 5 := fun a => if h : a-1 < n then c ⟨a-1,h⟩ else 0
    apply no
    refine ⟨s,?_⟩
    intro a d ha hd last left right
    have h1 : a-1 < n := by omega
    have h2 : a+d-1 < n := by omega
    have h3 : a+2*d-1 < n := by omega
    simp only [s,dite_eq_left h1,dite_eq_left h2,dite_eq_left h3] at left right
    exact bad ⟨⟨_,h1⟩,⟨_,h2⟩,⟨_,h3⟩,by dsimp; omega,by dsimp; omega,by dsimp; omega,left,right⟩

theorem threshold_of_unsat (hu : query.Unsat) :
    ∀ n : Nat, VanDerWaerden.P n ↔ 171 ≤ n := by
  intro n
  rw [forced, Small.classify (cover_of_unsat hu) n]
  omega

theorem no729_of_lrat (cert : Array IntAction) (ok : check cert query = true) :
    ¬ Census.atLeast Small.values 5980 729 :=
  no729_of_unsat (check_sound cert query ok)

theorem threshold_of_lrat (cert : Array IntAction) (ok : check cert query = true) :
    ∀ n : Nat, VanDerWaerden.P n ↔ 171 ≤ n :=
  threshold_of_unsat (check_sound cert query ok)

#print axioms W53Bridge.sat_of_729
#print axioms W53Bridge.no729_of_lrat
#print axioms W53Bridge.threshold_of_lrat

end W53Bridge
