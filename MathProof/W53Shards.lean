module
public import MathProof.W53Search
import all MathProof.W53Search
import all MathProof.W53Projection
import all MathProof.W53Census
import all MathProof.W53Mask
import all MathProof.W53

/-!
# Depth-five parallelization of the compact search

A projection is split over 256 residues, in preorder, starting at zero.
The split happens on entry after five inclusions. Skipping an index in
the loop does not allocate a second serial number for the same prefix.
A logical check of an output row is idempotent, so it can be repeated
when the loop continues with the same selected sites.
-/

public section
namespace MathProof.W53.Shards
open Mask Search

/-- The immediate test at function entry. -/
def emit (v : List Nat) (cut : Nat) (ok : Sites → Bool) (s : Sites) : Bool :=
  decide (mass v s < cut) || ok s

def eager (v : List Nat) (cut : Nat) (ok : Sites → Bool) : Sites → List Nat → Bool
  | s, [] => emit v cut ok s
  | s, i :: xs =>
    emit v cut ok s &&
    (if estimate v s (i :: xs) < cut then true
     else (!clean (put s i) || eager v cut ok (put s i) xs) && eager v cut ok s xs)

theorem emits {v cut ok s xs} (h : visit v cut ok s xs = true) : emit v cut ok s = true := by
  induction xs with
  | nil => exact h
  | cons i xs ih =>
    rw [visit] at h
    split at h
    · rename_i low
      have hcut : mass v s < cut := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) low
      simp [emit,hcut]
    · exact ih ((Bool.and_eq_true _ _).mp h).2

theorem eager_eq (v cut ok s xs) : eager v cut ok s xs = visit v cut ok s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [eager,ih,ih,← visit]
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true]
    exact ⟨And.right,fun pass => ⟨emits pass,pass⟩⟩

def bounded (v : List Nat) (top : Nat) : Prop :=
  ∀ i : Fin 171, v[i.val]?.getD 0 ≤ top

theorem insert_bound {v top} (len : v.length = 171) (bd : bounded v top)
    (s : Sites) (j : Nat) : mass v (put s j) ≤ mass v s + top := by
  rw [sum_spec len,sum_spec len]
  have aux (n : Nat) (hn : n ≤ 171) :
      partialSum v (put s j) n ≤ partialSum v s n + (if j ≤ n then top else 0) := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      specialize ih (by omega)
      rw [partialSum,partialSum,put]
      by_cases eq : n+1 = j
      · have b : v[n]?.getD 0 ≤ top := bd ⟨n,hn⟩
        rw [ite_eq_right (show ¬j ≤ n by omega)] at ih
        rw [ite_eq_left (show j ≤ n+1 by omega)]
        simp only [eq,decide_true,Bool.or_true,ite_true]
        omega
      · simp only [eq,decide_false,Bool.or_false]
        simp only [show j ≤ n+1 ↔ j ≤ n by omega]
        omega
  have := aux 171 (by decide)
  split at this <;> omega

abbrev Worker := Fin 256

structure Run where
  size : Nat
  passes : Worker → Bool

def emptyRun : Run := ⟨0, fun _ => true⟩

def next (x y : Run) : Run :=
  ⟨x.size + y.size, fun j => x.passes j && y.passes j⟩

def allPass (x : Run) : Prop := ∀ j, x.passes j = true

theorem all_next (x y : Run) : allPass (next x y) ↔ allPass x ∧ allPass y := by
  simp only [allPass,next,Bool.and_eq_true,forall_and]

theorem all_empty : allPass emptyRun := fun _ => rfl

def assign (start : Nat) (b : Bool) : Run :=
  ⟨1,fun j => if start % 256 = j.val then b else true⟩

theorem all_assign (start : Nat) (b : Bool) : allPass (assign start b) ↔ b = true := by
  constructor
  · intro h
    simpa only [assign,ite_true] using h ⟨start % 256,Nat.mod_lt _ (by decide)⟩
  · intro eq j
    simp [assign,eq]

/-- The serial counter advances only at an inclusion at the specified
depth. It does so even if the resulting subtree will be pruned at once. -/
def dispatch (v : List Nat) (cut : Nat) (ok : Sites → Bool) :
    Nat → Nat → Sites → List Nat → Run
  | start, 0, s, xs => assign start (eager v cut ok s xs)
  | _, _+1, _, [] => emptyRun
  | start, d+1, s, i::xs =>
    if estimate v s (i::xs) < cut then emptyRun
    else
      let child := if clean (put s i) then dispatch v cut ok start d (put s i) xs else emptyRun
      next child (dispatch v cut ok (start+child.size) (d+1) s xs)

theorem span (v cut ok start d s xs) :
    (dispatch v cut ok start d s xs).size ≤ xs.length^d := by
  induction xs generalizing start d s with
  | nil =>
    cases d <;> simp [dispatch,emptyRun,assign]
  | cons i xs ih =>
    cases d with
    | zero => simp [dispatch,assign]
    | succ d =>
      have budget : xs.length^d + xs.length^(d+1) ≤ (i::xs).length^(d+1) := by
        rw [List.length_cons,Nat.pow_succ,Nat.pow_succ,Nat.add_comm,← Nat.mul_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
      rw [dispatch]
      split
      · exact Nat.zero_le _
      · refine Nat.le_trans (Nat.add_le_add ?_ (ih _ (d+1) s)) budget
        split
        · exact ih _ d _
        · exact Nat.zero_le _

theorem dispatch_eq {v top} (len : v.length = 171) (bd : bounded v top)
    (cut ok start d s xs) (small : d = 0 ∨ mass v s + (d-1)*top < cut) :
    allPass (dispatch v cut ok start d s xs) ↔ visit v cut ok s xs = true := by
  induction xs generalizing start d s with
  | nil =>
    cases d with
    | zero => rw [dispatch,all_assign,eager_eq]
    | succ d =>
      have low : mass v s < cut := by omega
      simp [dispatch,all_empty,visit,low]
  | cons i xs ih =>
    cases d with
    | zero => rw [dispatch,all_assign,eager_eq]
    | succ d =>
      rw [dispatch,visit]
      split
      · simp only [all_empty]
      · have h : d = 0 ∨ mass v (put s i) + (d-1)*top < cut := by
          have le := insert_bound len bd s i
          cases d with
          | zero => exact Or.inl rfl
          | succ d =>
            right
            simp only [Nat.succ_sub_one,Nat.succ_ne_zero,false_or,Nat.succ_mul] at small ⊢
            omega
        rw [all_next,ih _ _ _ small,Bool.and_eq_true]
        cases flag : clean (put s i) <;> simp [all_empty,ih _ _ _ h]
/-- A serial traversal records the five-site prefixes in their natural order.
Keeping the selected sites makes the order independent of worker IDs. -/
def order (v : List Nat) (cut : Nat) : Nat → Sites → List Nat → List Sites
  | 0, s, _ => [s]
  | _+1, _, [] => []
  | d+1, s, i::xs =>
    if estimate v s (i::xs) < cut then []
    else
      (if clean (put s i) then order v cut d (put s i) xs else []) ++
        order v cut (d+1) s xs

theorem serial_count (v cut ok start d s xs) :
    (dispatch v cut ok start d s xs).size = (order v cut d s xs).length := by
  induction xs generalizing start d s with
  | nil => cases d <;> simp [dispatch,assign,emptyRun,order]
  | cons i xs ih =>
    cases d with
    | zero => rfl
    | succ d =>
      rw [dispatch,order]
      split
      · rfl
      · cases flag : clean (put s i) <;> simp [next,emptyRun,ih]

def finish (v masks : List Nat) (r : Bool) (s : Sites) : Bool :=
  decide (compressed r (code (flip s)) < compressed r (code s)) ||
    eager v 5981 (record masks) s (positions (!r))

theorem finish_eq (v masks r) : finish v masks r = extend v masks r := by
  funext s
  simp only [finish,extend,eager_eq]

def jobs (v masks : List Nat) (r : Bool) :=
  dispatch v 2991 (finish v masks r) 0 5 (fun _ => false) (positions r)

def prefixes (v : List Nat) (r : Bool) :=
  order v 2991 5 (fun _ => false) (positions r)

def completed (v masks : List Nat) : Prop :=
  ∀ (r : Bool) (id : Worker), (jobs v masks r).passes id = true

theorem no_wrap (v masks : List Nat) (r : Bool) : (jobs v masks r).size < 2^64 := by
  have le : (positions r).length ≤ 86 := by cases r <;> decide +kernel
  exact Nat.lt_of_le_of_lt (span _ _ _ _ _ _ _)
    (Nat.lt_of_le_of_lt (Nat.pow_le_pow_left le 5) (by decide +kernel))

theorem zero_mass (v : List Nat) : mass v (fun _ => false) = 0 := by
  have aux (l : List Nat) (j : Nat) : amount (fun _ => false) j l = 0 := by
    induction l generalizing j with
    | nil => rfl
    | cons a l ih => simp [amount,ih]
  exact aux v 0

theorem assembled (v masks : List Nat) (len : v.length = 171)
    (bd : bounded v 281) : completed v masks ↔ scan v masks = true := by
  have axis (r : Bool) : allPass (jobs v masks r) ↔ inspectAxis v masks r = true := by
    rw [jobs,finish_eq]
    exact dispatch_eq len bd _ _ _ _ _ _ (Or.inr (by rw [zero_mass]; decide))
  rw [scan,Bool.and_eq_true,← axis,← axis]
  exact ⟨fun done => ⟨done false,done true⟩,fun ⟨x,y⟩ r => by cases r; exact x; exact y⟩

theorem certification (v masks : List Nat) (bd : bounded v 281) (symm : mirror v)
    (checked : Mask.check v 5980 masks = true) :
    (∀ r, (jobs v masks r).size = (prefixes v r).length ∧ (jobs v masks r).size < 2^64) ∧
    (completed v masks ↔ scan v masks = true) ∧
    (completed v masks → covers v 5980 masks ∧ ∀ n : Nat, feasible n ↔ n < 171) := by
  have joined := assembled v masks (of_decide_eq_true ((Bool.and_eq_true _ _).mp checked).1) bd
  exact ⟨fun r => ⟨serial_count _ _ _ _ _ _ _,no_wrap v masks r⟩,joined,
    fun done => Search.certification v masks symm checked (joined.mp done)⟩

/-- Omit the nonmaximal set {1,4}. At depth two the prefixes
{1,3}, {1,4}, {3,4} have serials 255, 256, 257 in this example.
Only residue zero sees the omission. -/
def exampleRun (masks : List Nat) : Run :=
  dispatch (List.replicate 171 1) 2 (fun s => masks.contains (code s))
    255 2 (fun _ => false) [1,3,4]

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem regression :
    (exampleRun [5,12,13]).size = 3 ∧
    (exampleRun [5,12,13]).passes 255 = true ∧
    (exampleRun [5,12,13]).passes 0 = false ∧
    (exampleRun [5,12,13]).passes 1 = true ∧
    (exampleRun [5,9,12,13]).passes 0 = true := by decide +kernel

end MathProof.W53.Shards
