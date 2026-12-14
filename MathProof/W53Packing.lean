module
public import MathProof.W53
import all MathProof.W53

/-!
# Five disjoint color classes

The expensive hypothesis is that the external list includes every high-scoring
progression-free subset. Soundness only needs inclusion. Extra rows do not
invalidate the implication. The check of the gain bound uses no ordering of the
list and no claims about how it was obtained.
-/

public section
namespace MathProof.W53

/-- A natural-number mask and the amount above 33999. -/
abbrev Item := Nat × Nat

def compatible (x y : Item) : Prop := x.1 &&& y.1 = 0

def rest (x : Item) (l : List Item) : List Item :=
  l.filter fun y => decide (x.1 &&& y.1 = 0 ∧ y.2 ≤ x.2)

/-- Either every member of a putative family scores too little, or one
of its largest members leaves a strictly smaller instance. -/
def below : Nat → Nat → List Item → Bool
  | 0, need, _ => decide (0 < need)
  | k+1, need, l =>
    decide (0 < need) && l.all fun x =>
      decide ((k+1)*x.2 < need) || below k (need - x.2) (rest x l)

theorem compatible_comm {x y : Item} (h : compatible x y) : compatible y x :=
  (Nat.and_comm y.1 x.1).trans h

theorem sum_bound (xs : List Item) (m : Nat) (h : ∀ x ∈ xs, x.2 ≤ m) :
    (xs.map Prod.snd).sum ≤ xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t := List.forall_mem_cons.mp h
    have u := Nat.add_le_add t.1 (ih t.2)
    simpa only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm (xs.length * m) m] using u

/-- Zero-gain colors need no entry. Every compatible family of length at
most k then has total gain strictly below need. -/
theorem sound (k need : Nat) (l xs : List Item)
    (hl : xs.length ≤ k) (hw : xs.Pairwise compatible)
    (hin : ∀ x ∈ xs, x.2 = 0 ∨ x ∈ l)
    (check : below k need l = true) : (xs.map Prod.snd).sum < need := by
  induction k generalizing need l xs with
  | zero =>
    simpa [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hl)] using
      (of_decide_eq_true check : 0 < need)
  | succ k ih =>
    have checked := (Bool.and_eq_true _ _).mp (show (decide (0 < need) &&
       l.all (fun x => decide ((k+1)*x.2 < need) || below k (need-x.2) (rest x l))) = true
          from check)
    have pos := of_decide_eq_true checked.1
    by_cases ne : xs = []
    · simpa [ne] using pos
    let x := List.maxOn Prod.snd xs ne
    have hx : x ∈ xs := List.maxOn_mem
    have biggest (y : Item) (hy : y ∈ xs) : y.2 ≤ x.2 := List.le_apply_maxOn_of_mem hy
    have lim := Nat.le_trans (sum_bound xs x.2 biggest) (Nat.mul_le_mul_right x.2 hl)
    by_cases short : (k+1)*x.2 < need
    · exact Nat.lt_of_le_of_lt lim short
    have mem : x ∈ l := (hin x hx).resolve_left fun h => short (by simpa [h] using pos)
    have sub := ((Bool.or_eq_true _ _).mp (List.all_eq_true.mp checked.2 x mem)).resolve_left
      (fun h => short (of_decide_eq_true h))
    have hp := List.perm_cons_erase hx
    have pair := List.pairwise_cons.mp (hw.perm hp compatible_comm)
    have rest_mem (y : Item) (hy : y ∈ xs.erase x) : y.2 = 0 ∨ y ∈ rest x l :=
      let m := List.mem_of_mem_erase hy
      (hin y m).imp_right fun h =>
        List.mem_filter.mpr ⟨h, decide_eq_true ⟨pair.1 y hy, biggest y m⟩⟩
    have hlen : (xs.erase x).length ≤ k :=
      Nat.le_of_succ_le_succ (hp.length_eq ▸ hl : (x :: xs.erase x).length ≤ k+1)
    have bound := ih (need-x.2) (rest x l) (xs.erase x) hlen pair.2 rest_mem sub
    have mass := (hp.map Prod.snd).sum_nat
    have link : (xs.map Prod.snd).sum = x.2 + ((xs.erase x).map Prod.snd).sum := mass
    omega


/-- Bit 0 is site 1. No out-of-range bits are set. -/
def represents (s : Sites) (x : Item) : Prop :=
  x.2 = score s - 33999 ∧ ∀ i : Nat, x.1.testBit i = true ↔ i < 171 ∧ s (i+1) = true

def complete (l : List Item) : Prop :=
  ∀ s, freeSet s → 34000 ≤ score s → ∃ x ∈ l, represents s x

def usable (l : List Item) (s : Sites) (x : Item) : Prop :=
  (x.2 = 0 ∨ x ∈ l) ∧ x.2 = score s - 33999 ∧
    ∀ i : Nat, x.1.testBit i = true → i < 171 ∧ s (i+1) = true

theorem exists_item {l : List Item} (all : complete l) (s : Sites) (hs : freeSet s) :
    ∃ x, usable l s x :=
  if h : 34000 ≤ score s then
    (all s hs h).elim fun x hx =>
      ⟨x, Or.inr hx.1, hx.2.1, fun i => (hx.2.2 i).mp⟩
  else
    ⟨(0,0), Or.inl rfl, (show 0 = score s - 33999 by omega), fun i h => by simp at h⟩

theorem usable_compatible {l : List Item} {s t : Sites} {x y : Item}
    (hx : usable l s x) (hy : usable l t y) (st : apart s t) : compatible x y := by
  apply Nat.eq_of_testBit_eq
  exact fun i => (Nat.testBit_and x.1 y.1 i).trans ((Bool.eq_false_iff.mpr fun h =>
    let hh := (Bool.and_eq_true _ _).mp h
    let hi := hx.2.2 i hh.1
    let hj := hy.2.2 i hh.2
    Bool.eq_false_iff.mp (st (i+1) (Nat.zero_lt_succ i) hi.1 hi.2) hj.2).trans
      (Nat.zero_testBit i).symm)

/-- Truncation at zero can only increase the sum of the five differences. -/
theorem gain_needed (f g : Fin 5 → Nat) (h : ∀ i, f i = g i - 33999) (hs : sum5 g = 171001) :
    1006 ≤ (((List.finRange 5).map f).sum) := by
  have eq : ((List.finRange 5).map f).sum =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + 0)))) := rfl
  grind [sum5]

theorem obstruction (l : List Item) (all : complete l) (limited : below 5 1006 l = true) :
    ¬ feasible 171 := by
  rintro ⟨c, hc⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice fun k =>
    exists_item all (fiber c k) (class_free hc k)
  let xs := (List.finRange 5).map f
  have pair : xs.Pairwise compatible :=
    List.pairwise_map.mpr (List.Pairwise.imp (fun {i j} h =>
      usable_compatible (hf i) (hf j) (distinct h)) (List.nodup_finRange 5))
  have inside (x : Item) (hx : x ∈ xs) : x.2 = 0 ∨ x ∈ l :=
    (List.mem_map.mp hx).elim fun i h => h.2 ▸ (hf i).1
  have upper := sound 5 1006 l xs (by simp [xs]) pair inside limited
  have lower := gain_needed (Prod.snd ∘ f) (fun k => score (fiber c k)) (fun k => (hf k).2.1)
    ((by_color c 171).trans total)
  exact Nat.not_lt_of_ge lower (by simpa only [xs, List.map_map] using upper)


end MathProof.W53
