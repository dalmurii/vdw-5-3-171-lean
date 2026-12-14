module
public import MathProof.W53Packing
import all MathProof.W53
import all MathProof.W53Packing

/-!
# A second obstruction using pairs only

Change the weights by assigning one extra point to each entry of a finite list.
The old enumeration is still sufficient if its missing sets cannot exceed the new
cap. Five pairs of consecutive colors in a cycle then count every position twice.
-/

public section
namespace MathProof.W53

/-- Extra unit weights, indexed by bit number. Repetitions are allowed. -/
abbrev Extras := List (Fin 171)

def inc (bits : Nat → Bool) : Extras → Nat
  | [] => 0
  | i :: is => (if bits i.val then 1 else 0) + inc bits is

def raised (p : Extras) (s : Sites) : Nat := score s + inc (fun k => s (k+1)) p

def raiseItem (p : Extras) (cap : Nat) (x : Item) : Item :=
  (x.1, 33999 + x.2 + inc x.1.testBit p - cap)

def reduced (p : Extras) (cap : Nat) (l : List Item) : List Item :=
  (l.map (raiseItem p cap)).filter fun x => decide (0 < x.2)

theorem inc_bound (bits : Nat → Bool) (p : Extras) : inc bits p ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons i is ih =>
    simp only [inc, List.length_cons]
    split <;> omega

theorem inc_mask {x : Item} {s : Sites} (h : represents s x) (p : Extras) :
    inc x.1.testBit p = inc (fun k => s (k+1)) p := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    simp only [inc, ih, h.2, i.isLt, true_and]

theorem additions (p : Extras) (c : Nat → Fin 5) :
    sum5 (fun k => inc (fun a => fiber c k (a+1)) p) = p.length := by
  induction p with
  | nil => rfl
  | cons i is ih =>
    simp only [sum5, inc, List.length_cons, fiber, beq_iff_eq] at *
    grind

theorem raised_total (p : Extras) (c : Nat → Fin 5) :
    sum5 (fun k => raised p (fiber c k)) = 171001 + p.length := by
  have a : sum5 (fun k => score (fiber c k)) = 171001 := (by_color c 171).trans total
  have b := additions p c
  simp only [sum5, raised] at *
  omega

theorem raised_item {l : List Item} {cap : Nat} {p : Extras} (all : complete l)
    (fits : 33999 + p.length ≤ cap) (s : Sites) (hs : freeSet s) :
    ∃ x, usable l s x ∧ raised p s ≤ cap + (raiseItem p cap x).2 := by
  by_cases h : 34000 ≤ score s
  · obtain ⟨x, hx, eq⟩ := all s hs h
    refine ⟨x, ⟨Or.inr hx, eq.1, fun i => (eq.2 i).mp⟩, ?_⟩
    simp only [raiseItem, raised, inc_mask eq, eq.1]
    omega
  · obtain ⟨x, hx⟩ := exists_item all s hs
    refine ⟨x, hx, ?_⟩
    have := inc_bound (fun k => s (k+1)) p
    unfold raised
    omega

theorem raised_in {s : Sites} {x : Item} {l : List Item} {p : Extras} {cap : Nat}
    (fits : 33999 + p.length ≤ cap) (h : usable l s x) :
    (raiseItem p cap x).2 = 0 ∨ raiseItem p cap x ∈ reduced p cap l := by
  by_cases z : (raiseItem p cap x).2 = 0
  · exact Or.inl z
  · have mem : x ∈ l := h.1.resolve_left fun e => z (by
      have := inc_bound x.1.testBit p
      simp only [raiseItem]
      omega)
    exact Or.inr (List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨x,mem,rfl⟩, decide_eq_true (Nat.pos_of_ne_zero z)⟩)

theorem two_bound {p : Extras} {cap need : Nat} {l : List Item}
    (all : complete l) (fits : 33999 + p.length ≤ cap)
    (test : below 2 need (reduced p cap l) = true)
    {s t : Sites} (hs : freeSet s) (ht : freeSet t) (dis : apart s t) :
    raised p s + raised p t < 2*cap + need := by
  obtain ⟨x,hx,bx⟩ := raised_item all fits s hs
  obtain ⟨y,hy,by'⟩ := raised_item all fits t ht
  let a := raiseItem p cap x
  let b := raiseItem p cap y
  have ok : compatible a b := usable_compatible (x:=x) (y:=y) hx hy dis
  have pair : [a,b].Pairwise compatible := by simp [ok]
  have mem : ∀ z ∈ [a,b], z.2 = 0 ∨ z ∈ reduced p cap l :=
    List.forall_mem_cons.mpr ⟨raised_in fits hx,
      List.forall_mem_cons.mpr ⟨raised_in fits hy, fun z h => by cases h⟩⟩
  have upper := sound 2 need (reduced p cap l) [a,b] (Nat.le_refl 2) pair mem test
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a, b] at upper
  omega

/-- Five inequalities suffice, though the hypothesis covers every pair. -/
theorem ring_sum (f : Fin 5 → Nat) (n : Nat)
    (h : ∀ i j, i ≠ j → f i + f j < n) : 2 * sum5 f ≤ 5 * (n-1) := by
  have a := h 0 1 (by decide)
  have b := h 1 2 (by decide)
  have c := h 2 3 (by decide)
  have d := h 3 4 (by decide)
  have e := h 4 0 (by decide)
  unfold sum5
  omega

theorem raised_obstruction (p : Extras) (cap need : Nat) (l : List Item)
    (all : complete l) (fits : 33999 + p.length ≤ cap)
    (gap : 5 * (2*cap + need - 1) < 2 * (171001 + p.length))
    (test : below 2 need (reduced p cap l) = true) : ¬ feasible 171 := by
  rintro ⟨c,hc⟩
  have upper := ring_sum (fun k => raised p (fiber c k)) (2*cap + need)
    (fun i j h => two_bound all fits test (class_free hc i) (class_free hc j) (distinct h))
  rw [raised_total] at upper
  exact Nat.not_lt_of_ge upper gap

end MathProof.W53
