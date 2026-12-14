module
public import MathProof.W53Bonus
import all MathProof.W53
import all MathProof.W53Packing
import all MathProof.W53Bonus

/-!
# Testing only the two largest adjusted scores

For largest scores A ≥ B, the total is at most A + 4B. A large isolated
entry cannot be paired with a missing entry unless A + 4L reaches that
total, where L bounds the missing entries. If B exceeds L, both masks
are listed and we can use 2(A + 4B) ≤ 5(A + B).
-/

public section
namespace MathProof.W53

/-- Rescore each original entry using the extra unit weights. -/
def prices (p : Extras) (l : List Item) : List Item := l.map (raiseItem p 0)

def pairBound (outsideLimit totalPoints : Nat) (l : List Item) : Bool :=
  decide (5 * outsideLimit < totalPoints) && l.all fun x =>
    decide (x.2 + 4 * outsideLimit < totalPoints) &&
      (decide (5*x.2 < totalPoints) ||
        l.all fun y => decide (x.1 &&& y.1 ≠ 0) || decide (5*(x.2+y.2) < 2*totalPoints))

theorem two_largest (f : Fin 5 → Nat) :
    ∃ i j : Fin 5, i ≠ j ∧ f j ≤ f i ∧ sum5 f ≤ f i + 4*f j := by
  let i := List.maxOn f (List.finRange 5) (by decide)
  have hi (k : Fin 5) : f k ≤ f i := List.le_apply_maxOn_of_mem (List.mem_finRange k)
  have hn : ∀ z : Fin 5, ((List.finRange 5).filter (· != z)) ≠ [] := by decide
  let j := List.maxOn f _ (hn i)
  have hj (k : Fin 5) (h : k ≠ i) : f k ≤ f j :=
    List.le_apply_maxOn_of_mem (xs := (List.finRange 5).filter (· != i)) (f := f)
      (List.mem_filter.mpr ⟨List.mem_finRange k, bne_iff_ne.mpr h⟩)
  have hjn : j ≠ i := bne_iff_ne.mp (List.mem_filter.mp
    (List.maxOn_mem (f := f) (h := hn i))).2
  refine ⟨i, j, Ne.symm hjn, hi j, ?_⟩
  grind [sum5]

theorem priced_color {s : Sites} {l : List Item} (all : complete l) (p : Extras)
    (hs : freeSet s) (high : 33999 + p.length < raised p s) :
    ∃ x, usable l s x ∧ raiseItem p 0 x ∈ prices p l ∧ (raiseItem p 0 x).2 = raised p s := by
  have z := inc_bound (fun k => s (k+1)) p
  have h : 34000 ≤ score s := by unfold raised at high; omega
  obtain ⟨x, hx, hr⟩ := all s hs h
  refine ⟨x, ⟨Or.inr hx, hr.1, fun i => (hr.2 i).mp⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨x,hx,rfl⟩
  · simp only [raiseItem, raised, hr.1, inc_mask hr]
    omega

theorem priced_obstruction (p : Extras) (l : List Item) (all : complete l)
    (test : pairBound (33999+p.length) (171001+p.length) (prices p l) = true) :
    ¬ feasible 171 := by
  rintro ⟨c, hc⟩
  obtain ⟨i, j, hij, rank, need⟩ := two_largest (fun k => raised p (fiber c k))
  rw [raised_total] at need
  unfold pairBound at test
  obtain ⟨low, ok⟩ := (Bool.and_eq_true _ _).mp test
  have small := of_decide_eq_true low
  obtain ⟨x, hx, xm, xp⟩ := priced_color all p (class_free hc i) (by omega)
  obtain ⟨single, checks⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp ok _ xm)
  have lowpair := of_decide_eq_true single
  obtain ⟨y,hy,ym,yp⟩ := priced_color all p (class_free hc j) (by omega)
  have scan := ((Bool.or_eq_true _ _).mp checks).resolve_left fun z => by
    have := of_decide_eq_true z
    omega
  have edge := (Bool.or_eq_true _ _).mp (List.all_eq_true.mp scan _ ym)
  have dis : (raiseItem p 0 x).1 &&& (raiseItem p 0 y).1 = 0 :=
    usable_compatible (x:=x) (y:=y) hx hy (distinct hij)
  have value := of_decide_eq_true (edge.resolve_left fun z => of_decide_eq_true z dis)
  omega

end MathProof.W53
