module
public import Init

/-!
# Five colors, progressions of length three

The witness for 170 is the public 85-periodic word in tools/lab.py,
packed as an integer with the first position as the least significant
base-five digit. The weight vector is a fixed input, independent of the
proof. No completeness or outcome of an external enumeration is assumed.
-/

public section
namespace MathProof.W53

def Free (n : Nat) (c : Nat → Fin 5) : Prop :=
  ∀ a d : Nat, 0 < a → 0 < d → a + 2 * d ≤ n →
    c a = c (a + d) → c (a + d) ≠ c (a + 2 * d)

def feasible (n : Nat) : Prop := ∃ c, Free n c

def passes (n : Nat) (c : Nat → Fin 5) : Bool :=
  (List.range (n + 1)).all fun a =>
    (List.range ((n - a) / 2 + 1)).all fun d =>
      decide (a = 0 ∨ d = 0 ∨ c a ≠ c (a+d) ∨ c (a+d) ≠ c (a+2*d))

/-- One period of the 170-position witness, indexed from one. -/
def seed (a : Nat) : Fin 5 :=
  ⟨(95871386851270802602751528136179033388190707055411744206394 / 5 ^ ((a - 1) % 85)) % 5,
    Nat.mod_lt _ (by decide)⟩

theorem passes_free {n : Nat} {c : Nat → Fin 5} (h : passes n c = true) : Free n c :=
  fun a d ha hd hend heq =>
    have ha' : a ∈ List.range (n + 1) := List.mem_range.mpr (by omega)
    have hd' : d ∈ List.range ((n - a) / 2 + 1) := List.mem_range.mpr (by omega)
    have ok := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h a ha') d hd')
    ((ok.resolve_left (Nat.ne_of_gt ha)).resolve_left (Nat.ne_of_gt hd)).resolve_left
      (fun bad => bad heq)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem seedPasses : passes 170 seed = true := by decide +kernel

theorem at_least_170 : feasible 170 := ⟨seed, passes_free seedPasses⟩

theorem no_short_period {c : Nat → Fin 5} (h : Free 171 c)
    (p : Nat) (hp : 0 < p) (hp' : p ≤ 85)
    (period : ∀ i : Nat, 0 < i → i + p ≤ 171 → c i = c (i+p)) : False :=
  h 1 p (by decide) hp (by omega) (period 1 (by decide) (by omega))
    ((period (1+p) (by omega) (by omega)).trans (congrArg c (by omega)))

abbrev Sites := Nat → Bool

/-- Positions are numbered starting at one. -/
def weights : List Nat := [
  571, 429, 413, 451, 479, 565, 471, 429, 570, 596, 612, 595,
  673, 669, 728, 624, 660, 764, 700, 713, 739, 842, 789, 785,
  727, 847, 844, 808, 765, 891, 852, 879, 852, 878, 980, 877,
  889, 964, 899, 959, 925, 991, 998, 1057, 1018, 1024, 1106, 1133,
  1064, 1068, 1103, 1100, 1088, 1074, 1107, 1161, 1090, 1162, 1149, 1145,
  1161, 1234, 1125, 1256, 1189, 1309, 1238, 1332, 1343, 1349, 1333, 1333,
  1389, 1402, 1372, 1403, 1410, 1470, 1530, 1434, 1481, 1547, 1601, 1562,
  1583, 1547, 1583, 1562, 1601, 1547, 1481, 1434, 1530, 1470, 1410, 1403,
  1372, 1402, 1389, 1333, 1333, 1349, 1343, 1332, 1238, 1309, 1189, 1256,
  1125, 1234, 1161, 1145, 1149, 1162, 1090, 1161, 1107, 1074, 1088, 1100,
  1103, 1068, 1064, 1133, 1106, 1024, 1018, 1057, 998, 991, 925, 959,
  899, 964, 889, 877, 980, 878, 852, 879, 852, 891, 765, 808,
  844, 847, 727, 785, 789, 842, 739, 713, 700, 764, 660, 624,
  728, 669, 673, 595, 612, 596, 570, 429, 471, 565, 479, 451,
  413, 429, 571]

def weight (i : Nat) : Nat := weights[i-1]?.getD 0

def subtotal (s : Sites) : Nat → Nat
  | 0 => 0
  | n+1 => subtotal s n + if s (n+1) then weight (n+1) else 0

def score (s : Sites) : Nat := subtotal s 171

def fiber (c : Nat → Fin 5) (k : Fin 5) : Sites := fun a => c a == k

def sum5 (f : Fin 5 → Nat) : Nat := f 0 + f 1 + f 2 + f 3 + f 4

theorem total : score (fun _ => true) = 171001 := by decide +kernel

theorem by_color (c : Nat → Fin 5) (n : Nat) :
    sum5 (fun k => subtotal (fiber c k) n) = subtotal (fun _ => true) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum5, subtotal, fiber, beq_iff_eq, ite_true] at *
    grind

/-- The enumerator starts indexing at zero. Its first parity is 1, 3, ... here. -/
def onOdd (s : Sites) : Sites := fun a => s a && decide (a % 2 = 1)
def onEven (s : Sites) : Sites := fun a => s a && !(decide (a % 2 = 1))

theorem split_mass (s : Sites) (n : Nat) :
    subtotal s n = subtotal (onOdd s) n + subtotal (onEven s) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [subtotal, onOdd, onEven] at *
    grind

theorem split_necessary (s : Sites) (hs : 34000 ≤ score s) :
    16946 ≤ score (onOdd s) ∨ 17055 ≤ score (onEven s) :=
  have split : score s = score (onOdd s) + score (onEven s) := split_mass s 171
  by omega

theorem top_two (f : Fin 5 → Nat) (hs : sum5 f = 171001) :
    ∃ i j : Fin 5, i ≠ j ∧ f j ≤ f i ∧ 34201 ≤ f i ∧
      171001 ≤ f i + 4 * f j ∧ (34000 ≤ f j ∨ 35005 ≤ f i) := by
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

def freeSet (s : Sites) : Prop :=
  ∀ a d : Nat, 0 < a → 0 < d → a + 2*d ≤ 171 →
    s a = true → s (a+d) = true → s (a+2*d) = false

def apart (s t : Sites) : Prop :=
  ∀ a : Nat, 0 < a → a ≤ 171 → s a = true → t a = false

def outside (s t : Sites) (a : Nat) : Prop := s a = false ∧ t a = false

def remaining (s t : Sites) : Prop :=
  ∃ c : Nat → Fin 3, ∀ a d : Nat, 0 < a → 0 < d → a + 2*d ≤ 171 →
    outside s t a → outside s t (a+d) → outside s t (a+2*d) →
    c a = c (a+d) → c (a+d) ≠ c (a+2*d)

/-- The members of the two distinguished colors, followed by the residual
three-color feasibility check. Only sites 1 through 171 enter the test. -/
def pairTest (s t : Sites) : Prop :=
  freeSet s ∧ freeSet t ∧ apart s t ∧ score t ≤ score s ∧
  34201 ≤ score s ∧ 171001 ≤ score s + 4 * score t ∧
  (34000 ≤ score t ∨ 35005 ≤ score s) ∧ remaining s t

def shrink (i j k : Fin 5) : Fin 3 :=
  ⟨(k.val - (if i < k then 1 else 0) - (if j < k then 1 else 0)) % 3,
    Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 1000000 in
theorem shrink_inj :
    ∀ i j k l : Fin 5, i ≠ j → k ≠ i → k ≠ j → l ≠ i → l ≠ j →
      shrink i j k = shrink i j l → k = l := by decide +kernel

theorem class_free {c : Nat → Fin 5} (hc : Free 171 c) (i : Fin 5) :
    freeSet (fiber c i) :=
  fun a d ha hd he h h' => Bool.eq_false_iff.mpr fun h'' =>
    hc a d ha hd he ((beq_iff_eq.mp h).trans (beq_iff_eq.mp h').symm)
      ((beq_iff_eq.mp h').trans (beq_iff_eq.mp h'').symm)

theorem distinct {c : Nat → Fin 5} {i j : Fin 5} (hij : i ≠ j) :
    apart (fiber c i) (fiber c j) :=
  fun _ _ _ h => Bool.eq_false_iff.mpr fun h' =>
    hij ((beq_iff_eq.mp h).symm.trans (beq_iff_eq.mp h'))

theorem rest_free {c : Nat → Fin 5} (hc : Free 171 c) {i j : Fin 5} (hij : i ≠ j) :
    remaining (fiber c i) (fiber c j) := by
  refine ⟨fun a => shrink i j (c a), ?_⟩
  intro a d ha hd he h₁ h₂ h₃ h₄ h₅
  have lift (u v : Nat) (hu : outside (fiber c i) (fiber c j) u)
      (hv : outside (fiber c i) (fiber c j) v) :
      shrink i j (c u) = shrink i j (c v) → c u = c v :=
    shrink_inj i j (c u) (c v) hij
      (fun h => Bool.eq_false_iff.mp hu.1 (beq_iff_eq.mpr h))
      (fun h => Bool.eq_false_iff.mp hu.2 (beq_iff_eq.mpr h))
      (fun h => Bool.eq_false_iff.mp hv.1 (beq_iff_eq.mpr h))
      (fun h => Bool.eq_false_iff.mp hv.2 (beq_iff_eq.mpr h))
  exact hc a d ha hd he (lift _ _ h₁ h₂ h₄) (lift _ _ h₂ h₃ h₅)

theorem select_pair (h : feasible 171) : ∃ s t, pairTest s t :=
  h.elim fun c hc =>
    let f (k : Fin 5) := score (fiber c k)
    have hsum : sum5 f = 171001 := (by_color c 171).trans total
    (top_two f hsum).elim fun i hi => hi.elim fun j hj =>
      ⟨fiber c i, fiber c j, class_free hc i, class_free hc j, distinct hj.1,
        hj.2.1, hj.2.2.1, hj.2.2.2.1, hj.2.2.2.2, rest_free hc hj.1⟩

def merge (s t : Sites) (f : Nat → Fin 3) (i : Nat) : Fin 5 :=
  if s i then 3 else if t i then 4 else ⟨(f i).val, by omega⟩

theorem merge_eq (s t : Sites) (f : Nat → Fin 3) (a b : Nat)
    (e : merge s t f a = merge s t f b) :
    s a = s b ∧ (s a = false → t a = t b ∧ (t a = false → f a = f b)) := by
  grind [merge]

theorem reconstruct {s t : Sites} (p : pairTest s t) : feasible 171 := by
  obtain ⟨hs, ht, _, _, _, _, _, f, hf⟩ := p
  refine ⟨merge s t f, ?_⟩
  intro a d ha hd he h₁ h₂
  have es := hs a d ha hd he
  have et := ht a d ha hd he
  have ef := hf a d ha hd he
  have e₁ := merge_eq s t f _ _ h₁
  have e₂ := merge_eq s t f _ _ h₂
  grind [outside]

theorem reduction : feasible 171 ↔ ∃ s t, pairTest s t :=
  ⟨select_pair, fun h => h.elim fun _ hs => hs.elim fun _ hst => reconstruct hst⟩

theorem lower_and_reduction :
    feasible 170 ∧ (feasible 171 ↔ ∃ s t, pairTest s t) ∧
      (∀ s, 34000 ≤ score s → 16946 ≤ score (onOdd s) ∨ 17055 ≤ score (onEven s)) :=
  ⟨at_least_170, reduction, split_necessary⟩

end MathProof.W53
