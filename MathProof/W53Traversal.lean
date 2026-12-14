module
public import MathProof.W53Direct
public import MathProof.W53Shards
import all MathProof.W53Direct
import all MathProof.W53Shards
import all MathProof.W53Search
import all MathProof.W53Projection
import all MathProof.W53Compact
import all MathProof.W53Census
import all MathProof.W53Mask
import all MathProof.W53

/-!
# Coverage of the two direct passes without symmetry reduction

This is a functional specification of the control flow in W53/direct/direct.c.
Sites are one-based. A selected point is inserted before filtering the
remaining choices. A loop continuation does not emit the same node again.
A job owns an entire subtree according to the first five selected sites.
The statement about the number of output rows is a separate premise.
-/

public section
namespace MathProof.W53.Traversal
open Mask Census Search

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Consecutive projection blocks of widths 18, 17, 16, 17 and 18.
The missing last site of the shorter parity does not occur in xs. -/
def limit (v : List Nat) : List Nat → List Nat → Nat
  | [], xs => best v 18 xs
  | b :: bs, xs =>
    best v 18 (xs.filter fun i => decide ((i-1)/2 < b)) +
      limit v bs (xs.filter fun i => decide (b ≤ (i-1)/2))

theorem limit_bound {v : List Nat} (len : v.length = 171) (bs xs : List Nat)
    {t : Sites} (free : freeSet t) (incl : inside t (selected xs)) :
    mass v t ≤ limit v bs xs := by
  induction bs generalizing t xs with
  | nil => exact best_bound len 18 xs free incl
  | cons b bs ih =>
    let a := selected (xs.filter fun i => decide ((i-1)/2 < b))
    let c := selected (xs.filter fun i => decide (b ≤ (i-1)/2))
    have both : inside t (union a c) := by
      intro i pos lim hit
      have mem := incl i pos lim hit
      simp [a,c,selected,union] at mem ⊢
      exact Or.imp (fun lo => ⟨mem,lo⟩) (fun hi => ⟨mem,hi⟩) (Nat.lt_or_ge _ _)
    exact Nat.le_trans (split_cost len both) (Nat.add_le_add
      (best_bound len 18 _ (inside_free (first t a) free) (other t a))
      (ih _ (inside_free (first t c) free) (other t c)))

def live (s : Sites) (xs : List Nat) (t : Sites) : Prop :=
  inside s t ∧ inside t (union s (selected xs))

theorem possible {v : List Nat} (len : v.length = 171) {s t : Sites}
    {xs : List Nat} (free : freeSet t) (state : live s xs t) :
    mass v t ≤ mass v s + limit v [18,35,51,68] xs :=
  Nat.le_trans (split_cost len state.2) (Nat.add_le_add (mono len (other t s))
    (limit_bound len _ _ (inside_free (first t (selected xs)) free) (other t (selected xs))))

theorem filter_live {s t : Sites} {xs : List Nat}
    (free : freeSet t) (state : live s xs t) : live s (Search.remaining s xs) t := by
  refine ⟨state.1, ?_⟩
  intro i pos lim hit
  have room := state.2 i pos lim hit
  have ok := clean_spec.mpr (inside_free (put_inside state.1 hit) free)
  simpa [Search.remaining,selected,union,ok] using room

theorem branches {s t : Sites} {i : Nat} {xs : List Nat}
    (free : freeSet t) (state : live s (i :: xs) t) :
    live (put s i) (Search.remaining (put s i) xs) t ∨ live s xs t := by
  obtain ⟨sub, room⟩ := state
  by_cases hit : t i = true
  · left
    apply filter_live free
    refine ⟨put_inside sub hit, ?_⟩
    simp [inside,union,selected,put] at room ⊢
    grind
  · right
    refine ⟨sub, ?_⟩
    simp [inside,union,selected] at room ⊢
    grind

theorem terminal {s t : Sites} (state : live s [] t) : inside t s := by
  simpa [inside,union,selected] using state.2

theorem less {s : Sites} {i : Nat} {xs : List Nat} {n : Nat}
    (enough : (i :: xs).length ≤ n+1) : (Search.remaining s xs).length ≤ n :=
  Nat.le_trans (List.length_filter_le _ xs) (Nat.le_of_succ_le_succ enough)

def now (v : List Nat) (cut : Nat) (out : Sites → List Nat) (s : Sites) :=
  if cut ≤ mass v s then out s else []

/-- These are exactly the children of the current call and all their
descendants. The row of the current call is handled once by 'now'. -/
def children (v : List Nat) (cut : Nat) (out : Sites → List Nat) :
    Nat → Sites → List Nat → List Nat
  | 0, _, _ => []
  | _+1, _, [] => []
  | n+1, s, i :: xs =>
    if mass v s + limit v [18,35,51,68] (i :: xs) < cut then []
    else
      let a := put s i
      now v cut out a ++ children v cut out n a (Search.remaining a xs) ++
        children v cut out n s xs

def walk (v : List Nat) (cut : Nat) (out : Sites → List Nat) (s : Sites) (xs : List Nat) :=
  now v cut out s ++ children v cut out xs.length s xs

/-- Any requested output from the target state is produced, including
when the target has further free extensions. -/
def produces (out : Sites → List Nat) (t : Sites) (x : Nat) : Prop :=
  ∀ s, inside s t → inside t s → x ∈ out s

theorem visit_target {v : List Nat} (len : v.length = 171) {cut out x t}
    (free : freeSet t) (high : cut ≤ mass v t) (goal : produces out t x)
    {n : Nat} {s : Sites} {xs : List Nat} (enough : xs.length ≤ n) (state : live s xs t) :
    x ∈ now v cut out s ++ children v cut out n s xs := by
  have done (a : Sites) (h : live a [] t) : x ∈ now v cut out a := by
    have final := terminal h
    rw [now, ite_eq_left (Nat.le_trans high (mono len final))]
    exact goal a h.1 final
  induction n generalizing s xs with
  | zero =>
    have eq : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
    subst xs
    exact List.mem_append_left _ (done s state)
  | succ n ih =>
    cases xs with
    | nil => exact List.mem_append_left _ (done s state)
    | cons i xs =>
      have ok := Nat.not_lt_of_ge (Nat.le_trans high (possible len free state))
      rw [children, ite_eq_right ok]
      rcases branches free state with includeSite | skip
      · exact List.mem_append_right _ (List.mem_append_left _ (ih (less enough) includeSite))
      · rcases List.mem_append.mp (ih (Nat.le_of_succ_le_succ enough) skip) with found | more
        · exact List.mem_append_left _ found
        · exact List.mem_append_right _ (List.mem_append_right _ more)

abbrev Worker := Fin 1024

/-- Zero-based site indices in the hash, one-based sites in this file. -/
def mix (h i : Nat) := ((h ^^^ (i-1)) * 16777619) % (2^32)

def assign (h : Nat) : Worker :=
  ⟨(h ^^^ (h >>> 16)) % 1024, Nat.mod_lt _ (by decide)⟩

/-- Before reaching the prescribed depth there is no goal to report.
At that depth a single job owns everything below this prefix. -/
def dispatch (v : List Nat) (cut : Nat) (out : Sites → List Nat) (j : Worker) :
    Nat → Nat → Nat → Sites → List Nat → List Nat
  | _, 0, h, s, xs => if assign h = j then walk v cut out s xs else []
  | 0, _+1, _, _, _ => []
  | _+1, _+1, _, _, [] => []
  | n+1, d+1, h, s, i :: xs =>
    if mass v s + limit v [18,35,51,68] (i :: xs) < cut then []
    else
      let a := put s i
      dispatch v cut out j n d (mix h i) a (Search.remaining a xs) ++
        dispatch v cut out j n (d+1) h s xs

/-- No injectivity or uniformity hypothesis on the hash is required. -/
theorem some_worker {v : List Nat} (len : v.length = 171)
    {top} (bound : Shards.bounded v top) {cut out x t}
    (free : freeSet t) (high : cut ≤ mass v t) (goal : produces out t x)
    {n : Nat} {s : Sites} {xs : List Nat} (enough : xs.length ≤ n) (state : live s xs t)
    (d h : Nat) (small : d = 0 ∨ mass v s + (d-1)*top < cut) :
    ∃ j, x ∈ dispatch v cut out j n d h s xs := by
  have base (fuel : Nat) (s : Sites) (xs : List Nat) (h : Nat) (st : live s xs t) :
      ∃ j, x ∈ dispatch v cut out j fuel 0 h s xs := by
    refine ⟨assign h, ?_⟩
    rw [dispatch,ite_eq_left rfl]
    exact visit_target len free high goal (Nat.le_refl xs.length) st
  have stop {s : Sites} (st : live s [] t) (low : mass v s < cut) : False :=
    Nat.not_lt_of_ge (Nat.le_trans high (mono len (terminal st))) low
  induction n generalizing s xs h d with
  | zero =>
    cases d with
    | zero => exact base _ _ _ _ state
    | succ d =>
      have eq : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero enough)
      subst xs
      exfalso
      exact stop state (by omega)
  | succ n ih =>
    cases d with
    | zero => exact base _ _ _ _ state
    | succ d =>
      cases xs with
      | nil =>
        exfalso
        exact stop state (by omega)
      | cons i xs =>
        have ok := Nat.not_lt_of_ge (Nat.le_trans high (possible len free state))
        rcases branches free state with includeSite | skip
        · have next : d = 0 ∨ mass v (put s i) + (d-1)*top < cut := by
            cases d with
            | zero => exact Or.inl rfl
            | succ d =>
              right
              have inc := Shards.insert_bound len bound s i
              simp only [Nat.succ_sub_one,Nat.succ_ne_zero,false_or,Nat.succ_mul] at small ⊢
              omega
          obtain ⟨j, yes⟩ := ih (less enough) includeSite d (mix h i) next
          refine ⟨j, ?_⟩
          rw [dispatch, ite_eq_right ok]
          exact List.mem_append_left _ yes
        · obtain ⟨j, yes⟩ := ih (Nat.le_of_succ_le_succ enough) skip (d+1) h small
          refine ⟨j, ?_⟩
          rw [dispatch, ite_eq_right ok]
          exact List.mem_append_right _ yes

/-- Nearest available projected coordinate to 42.5, right side first on ties. -/
def order (r : Bool) : List Nat :=
  let k := if r then 1 else 0
  ((List.range 43).flatMap fun d =>
    [site k (43+d), site k (42-d)]).filter fun i => decide (i ≤ 171)

theorem includes (r : Bool) : inside (axis r) (selected (order r)) := by
  intro i pos lim h
  simp only [selected,order,List.contains_iff_mem,List.mem_filter,
    List.mem_flatMap,List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq]
  refine ⟨?_,lim⟩
  by_cases near : (i-1)/2 ≤ 42
  · refine ⟨42-((i-1)/2),by omega,Or.inr ?_⟩
    cases r <;> simp [site,axis] at * <;> omega
  · refine ⟨((i-1)/2)-43,by omega,Or.inl ?_⟩
    cases r <;> simp [site,axis] at * <;> omega

/-- Each of the six ordered placements used by the C table.
The two new points are i and k. The third point must be in s. -/
def veto (s : Sites) (i k : Nat) : Prop :=
  ∃ a d : Nat, 0 < a ∧ 0 < d ∧ a + 2*d ≤ 171 ∧
    ((a = i ∧ a+d = k ∧ s (a+2*d) = true) ∨
     (a = k ∧ a+d = i ∧ s (a+2*d) = true) ∨
     (a = i ∧ a+2*d = k ∧ s (a+d) = true) ∨
     (a = k ∧ a+2*d = i ∧ s (a+d) = true) ∨
     (a+d = i ∧ a+2*d = k ∧ s a = true) ∨
     (a+d = k ∧ a+2*d = i ∧ s a = true))

theorem veto_iff {s : Sites} {i k : Nat}
    (newSite : freeSet (put s i)) (candidate : freeSet (put s k)) :
    freeSet (put (put s i) k) ↔ ¬ veto s i k := by
  constructor
  · rintro free ⟨a,d,ha,hd,lim,bad⟩
    have check := free a d ha hd lim
    simp only [put,Bool.or_eq_true,decide_eq_true_eq,Bool.eq_false_iff] at check
    grind
  · intro ok a d ha hd lim left mid
    apply Bool.eq_false_iff.mpr
    intro right
    have hi := newSite a d ha hd lim
    have hk := candidate a d ha hd lim
    apply ok
    refine ⟨a,d,ha,hd,lim,?_⟩
    simp only [put,Bool.or_eq_true,decide_eq_true_eq,Bool.eq_false_iff] at hi hk left mid right
    grind

def ready (s : Sites) (xs : List Nat) : Prop :=
  ∀ k ∈ xs, freeSet (put s k)

theorem start_ready (xs : List Nat) : ready (fun _ => false) xs := by
  intro k _ a d ha hd lim left mid
  simp [put] at left mid
  omega

theorem next_ready (s : Sites) (xs : List Nat) : ready s (Search.remaining s xs) :=
  fun _ h => clean_spec.mp (List.mem_filter.mp h).2

/-- Hence filtering by the entire new selection has exactly the same
effect as subtracting the union of the ordered-pair veto masks.
The list xs can belong to either parity. -/
theorem incremental {s : Sites} {xs : List Nat} {i : Nat}
    (old : ready s xs) (added : freeSet (put s i)) (k : Nat) :
    k ∈ Search.remaining (put s i) xs ↔ k ∈ xs ∧ ¬ veto s i k := by
  rw [Search.remaining,List.mem_filter,clean_spec]
  exact and_congr_right fun member => veto_iff added (old k member)

theorem filtered_again {s : Sites} {xs : List Nat} {i : Nat}
    (added : freeSet (put s i)) (k : Nat) :
    k ∈ Search.remaining (put s i) xs ↔
      k ∈ Search.remaining s xs ∧ ¬ veto s i k := by
  simp only [Search.remaining,List.mem_filter,clean_spec]
  constructor
  · rintro ⟨mem, both⟩
    have alone : freeSet (put s k) := by
      apply inside_free _ both
      simp [inside,put]
      grind
    exact ⟨⟨mem,alone⟩,(veto_iff added alone).mp both⟩
  · rintro ⟨⟨mem,alone⟩,allow⟩
    exact ⟨mem,(veto_iff added alone).mpr allow⟩

def finish (v : List Nat) (r : Bool) (s : Sites) :=
  walk v 5981 (fun b => [code b]) s (Search.remaining s (order (!r)))

def job (v : List Nat) (r : Bool) (j : Worker) :=
  dispatch v 2991 (finish v r) j (order r).length 5 2166136261
    (fun _ => false) (order r)

/-- The first five choices identify the worker, including when a later
solution extends a set that already reached one or both thresholds. -/
theorem both_passes {v : List Nat} (len : v.length = 171) (bound : Shards.bounded v 281)
    {r : Bool} {t : Sites} (free : freeSet t) (high : 5981 ≤ mass v t)
    (big : 2991 ≤ mass v (meet t (axis r))) :
    ∃ j, code t ∈ job v r j := by
  have sub := first t (axis r)
  have start : live (fun _ => false) (order r) (meet t (axis r)) := by
    constructor
    · simp [inside]
    · intro i pos lim h
      exact (Bool.or_eq_true _ _).mpr
        (Or.inr (includes r i pos lim (other t (axis r) i pos lim h)))
  have stage : produces (finish v r) (meet t (axis r)) (code t) := by
    intro a outof into
    have st : live a (order (!r)) t := by
      constructor
      · exact fun i pos lim e => sub i pos lim (outof i pos lim e)
      · intro i pos lim e
        apply (Bool.or_eq_true _ _).mpr
        exact (one_of_two r i).imp
          (fun h => into i pos lim ((Bool.and_eq_true _ _).mpr ⟨e,h⟩))
          (includes (!r) i pos lim)
    have done : produces (fun b => [code b]) t (code t) := by
      intro b bt tb
      exact List.mem_singleton.mpr (same_code tb bt)
    exact visit_target len free high done (Nat.le_refl _) (filter_live free st)
  exact some_worker len bound (inside_free sub free) big stage (Nat.le_refl _) start
    5 2166136261 (Or.inr (by rw [Shards.zero_mass]; decide))

def index (r : Bool) := if r then 1 else 0

theorem chosen (r : Bool) (x : Nat) :
    Direct.qualifies (index r) x = true ↔ 2991 ≤ mass Small.values (meet (decode x) (axis r)) := by
  have f : (fun i => x.testBit i && decide (i%2 = index r)) =
      (fun i => meet (decode x) (axis r) (i+1)) := by
    funext i
    unfold meet decode axis index
    simp only [Nat.add_sub_cancel]
    have eq : i%2 = (if r then 1 else 0) ↔ (i+1)%2 = (if r then 0 else 1) := by
      cases r <;> simp <;> omega
    simp only [eq]
  rw [Direct.qualifies, decide_eq_true_eq, f]
  rfl

theorem good_row {x : Nat} (e : eligible Small.values Small.cap x) :
    freeSet (decode x) ∧ 5981 ≤ mass Small.values (decode x) ∧ code (decode x) = x := by
  obtain ⟨s, hs, high, rep⟩ := e
  have same : ∀ i, 0 < i → i ≤ 171 → (decode x i = true ↔ s i = true) := by
    intro i pos lim
    rw [decode,rep,Nat.sub_add_cancel pos,and_iff_right (by omega : i-1 < 171)]
  have a : inside s (decode x) := fun i p l => (same i p l).mpr
  have b : inside (decode x) s := fun i p l => (same i p l).mp
  refine ⟨inside_free b hs, Nat.le_trans high (mono (by decide +kernel) a), ?_⟩
  rw [same_code b a]
  exact Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.mpr ((encode_spec s 171 i).trans (rep i).symm)

def rows (r : Bool) := (List.finRange 1024).flatMap (job Small.values r)

theorem contains {x : Nat} {r : Bool} (e : eligible Small.values Small.cap x)
    (q : Direct.qualifies (index r) x = true) :
    ∃ j, x ∈ job Small.values r j := by
  have bd : Shards.bounded Small.values 281 := by unfold Shards.bounded; decide +kernel
  obtain ⟨free,high,eq⟩ := good_row e
  obtain ⟨j,hit⟩ := both_passes (by decide +kernel) bd free high ((chosen _ _).mp q)
  rw [eq] at hit
  exact ⟨j,hit⟩

theorem lower {xs : List Nat} (ok : family Small.values Small.cap xs) (r : Bool) :
    (xs.filter (Direct.qualifies (index r))).length ≤ (rows r).length := by
  apply List.Nodup.length_le_of_subset (ok.1.filter (Direct.qualifies (index r)))
  intro x mem
  obtain ⟨m,q⟩ := List.mem_filter.mp mem
  obtain ⟨j,hit⟩ := contains (ok.2 x m) q
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,hit⟩

def total (data : Bool → List Nat) := (data false).length + (data true).length

private theorem add_lower {xs : List Nat} (data : Bool → List Nat)
    (le : ∀ r, (xs.filter (Direct.qualifies (index r))).length ≤ (data r).length) :
    (Direct.tally xs).1 + (Direct.tally xs).2 ≤ total data :=
  Nat.add_le_add (le false) (le true)

theorem lower_total {xs : List Nat} (ok : family Small.values Small.cap xs) :
    (Direct.tally xs).1 + (Direct.tally xs).2 ≤ total rows :=
  add_lower rows (lower ok)

theorem upper_to_ceiling (h : total rows ≤ 738) : Direct.ceiling :=
  fun _ ok => Nat.le_trans (lower_total ok) h

theorem certification :
    (∀ s i k, freeSet (put s i) → freeSet (put s k) →
      (freeSet (put (put s i) k) ↔ ¬ veto s i k)) ∧
    (∀ x r, eligible Small.values Small.cap x → Direct.qualifies (index r) x = true →
      ∃ j, x ∈ job Small.values r j) ∧
    738 ≤ total rows ∧ (total rows ≤ 738 → Direct.ceiling) ∧
    (total rows ≤ 738 → ∀ n : Nat, feasible n ↔ n < 171) := by
  have checked := lower_total (checked_family Small.inspect_ok)
  rw [Direct.stored] at checked
  exact ⟨fun _ _ _ a b => veto_iff a b, fun _ _ e q => contains e q, checked, upper_to_ceiling,
    fun h => Small.by_count.2 (Direct.from_total (upper_to_ceiling h))⟩

/-- An eleven-site run. The first axis can reach the threshold in
six different five-point ways. The owner of the first prefix also
tests its six-point extension. The other axis contains a progression. -/
def tiny (r : Bool) (j : Worker) :=
  let v := List.replicate 171 1
  let a := [21,19,9,7,3,1]
  let b := [30,28,18,16,2]
  let xs := if r then b else a
  let ys := if r then a else b
  let out := fun s => walk v 9 (fun t => [code t]) s (Search.remaining s ys)
  dispatch v 5 out j xs.length 5 2166136261 (fun _ => false) xs

/-- A small executable regression, separate from the coverage theorem. -/
def regression : Bool :=
  tiny false 397 == [672563524,672530758,672530757,672563525,672432453,538345797,135692613] &&
  tiny false 887 == [672563521,672530755] &&
  tiny false 197 == [672563461] && tiny false 1017 == [672563269] &&
  tiny false 760 == [672301381] && tiny false 625 == [671514949] &&
  tiny false 0 == [] && tiny true 79 == [] && tiny true 0 == []

#guard regression

end MathProof.W53.Traversal
