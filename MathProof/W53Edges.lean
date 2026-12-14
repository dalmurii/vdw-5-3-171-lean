module
public import MathProof.W53Census
import all MathProof.W53
import all MathProof.W53Mask
import all MathProof.W53Census
import all MathProof.W53Pricing
import all MathProof.W53Packing

/-!
# Checking the compact calculation in bounded batches

Each batch is compared with the entire list, not just with itself.
Keep one orientation of a disjoint pair, smaller mask first. The edge
count is thus a count of unordered pairs even across batch boundaries.
-/

public section
namespace MathProof.W53.EdgeTable
open Census

def cost (v : List Nat) (x : Nat) := (Mask.tariff v x).2

def link (x y : Nat) : Bool := decide (x &&& y = 0) && decide (x < y)

def edges (ys xs : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun x => (ys.filter (link x)).map (fun y => (x,y))

def limit (v : List Nat) (p : Nat × Nat) := decide (cost v p.1 + cost v p.2 ≤ 11999)
def one (v : List Nat) (x : Nat) := decide (cost v x ≤ 6077)

abbrev Block (v ys xs : List Nat) (n : Nat) : Prop :=
  xs.all (row v 5980) = true ∧ xs.all (one v) = true ∧
  (edges ys xs).all (limit v) = true ∧ (edges ys xs).length = n

theorem append {v ys xs zs : List Nat} {a b : Nat}
    (left : Block v ys xs a) (right : Block v ys zs b) :
    Block v ys (xs ++ zs) (a+b) := by
  have distribute : edges ys (xs ++ zs) = edges ys xs ++ edges ys zs :=
    List.flatMap_append
  obtain ⟨r,s,t,u⟩ := left
  obtain ⟨r',s',t',u'⟩ := right
  simp only [Block,distribute,List.all_append,List.length_append,
    r,s,t,u,r',s',t',u',Bool.and_true,and_self]

theorem edges_mem (ys xs : List Nat) (x y : Nat) :
    (x,y) ∈ edges ys xs ↔ x ∈ xs ∧ y ∈ ys ∧ x &&& y = 0 ∧ x < y := by
  simp only [edges,List.mem_flatMap,List.mem_map,List.mem_filter,link,Bool.and_eq_true,
    decide_eq_true_eq, Prod.mk.injEq]
  grind

theorem edges_nodup {ys xs : List Nat} (clean : ys.Nodup) (distinct : xs.Nodup) :
    (edges ys xs).Nodup := by
  induction xs with
  | nil => simp [edges]
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp distinct
    change (((ys.filter (link x)).map (fun y => (x,y))) ++ edges ys xs).Nodup
    refine List.nodup_append.mpr ⟨?_, ih rest, ?_⟩
    · apply List.pairwise_map.mpr
      have kept : (ys.filter (link x)).Nodup := clean.sublist List.filter_sublist
      exact kept.imp fun {_ _} ne e => ne (congrArg Prod.snd e)
    · intro p hp q hq eq
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hp
      rw [← eq] at hq
      exact absent ((edges_mem _ _ _ _).mp hq).1

theorem bound {v xs : List Nat} {n x y : Nat} (test : Block v xs xs n)
    (hx : x ∈ xs) (hy : y ∈ xs) (dis : x &&& y = 0) (lt : x < y) :
    cost v x + cost v y ≤ 11999 :=
  of_decide_eq_true (List.all_eq_true.mp test.2.2.1 (x,y)
    ((edges_mem _ _ _ _).mpr ⟨hx,hy,dis,lt⟩))

theorem pair_check {v xs : List Nat} {n : Nat} (len : v.length = 171)
    (total : v.sum = 30000) (checked : Block v xs xs n) :
    Mask.check v 5980 xs = true := by
  unfold Mask.check pairBound
  rw [total]
  refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true len, (Bool.and_eq_true _ _).mpr
    ⟨by decide, List.all_eq_true.mpr ?_⟩⟩
  intro p hp
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
  have top : cost v x ≤ 6077 := of_decide_eq_true (List.all_eq_true.mp checked.2.1 x hx)
  refine (Bool.and_eq_true _ _).mpr ⟨decide_eq_true ?_, (Bool.or_eq_true _ _).mpr
    (Or.inr (List.all_eq_true.mpr ?_))⟩
  · change cost v x + 4*5980 < 30000
    omega
  intro q hq
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
  apply (Bool.or_eq_true _ _).mpr
  by_cases dis : x &&& y = 0
  · right
    apply decide_eq_true
    change 5*(cost v x + cost v y) < 2*30000
    rcases Nat.lt_trichotomy x y with smaller | equal | bigger
    · have := bound checked hx hy dis smaller
      omega
    · have nz : 5980 < cost v x := of_decide_eq_true
        ((Bool.and_eq_true _ _).mp (List.all_eq_true.mp checked.1 x hx)).2
      rw [← equal,Nat.and_self] at dis
      have zero (j : Nat) (w : List Nat) : Mask.amount (0 : Nat).testBit j w = 0 := by
        induction w generalizing j with
        | nil => rfl
        | cons _ _ ih => simp [Mask.amount, ih]
      have none : cost v x = 0 := by rw [dis]; exact zero _ _
      omega
    · have := bound checked hy hx ((Nat.and_comm y x).trans dis) bigger
      omega
  · exact Or.inl (decide_eq_true dis)

def pair (v : List Nat) (x y : Nat) : Prop :=
  eligible v 5980 x ∧ eligible v 5980 y ∧ x &&& y = 0 ∧ x < y

def statistics (v : List Nat) : Prop :=
  (∀ x, eligible v 5980 x → cost v x ≤ 6077) ∧
  (∃ x, eligible v 5980 x ∧ cost v x = 6077) ∧
  (∃ ps : List (Nat × Nat), ps.Nodup ∧ ps.length = 290 ∧
      ∀ x y, (x,y) ∈ ps ↔ pair v x y) ∧
  (∀ x y, pair v x y → cost v x + cost v y ≤ 11999) ∧
  ∃ x y, pair v x y ∧ cost v x + cost v y = 11999

theorem statistics_of_check {v xs : List Nat} (checked : Block v xs xs 290)
    (valid : family v 5980 xs) (upper : atMost v 5980 xs.length)
    (single : ∃ x ∈ xs, cost v x = 6077)
    (two : ∃ x ∈ xs, ∃ y ∈ xs, x &&& y = 0 ∧ x < y ∧ cost v x + cost v y = 11999) :
    statistics v := by
  have spec (x : Nat) : eligible v 5980 x ↔ x ∈ xs :=
    ⟨present valid upper, valid.2 x⟩
  have both (x y : Nat) : (x,y) ∈ edges xs xs ↔ pair v x y := by
    rw [edges_mem, pair, spec, spec]
  obtain ⟨x,hx,sx⟩ := single
  obtain ⟨z,hz,y,hy,dis,lt,e⟩ := two
  exact ⟨fun i hi => of_decide_eq_true (List.all_eq_true.mp checked.2.1 i ((spec i).mp hi)),
    ⟨x,valid.2 _ hx,sx⟩, ⟨edges xs xs,edges_nodup valid.1 valid.1,checked.2.2.2,both⟩,
    fun i j h => of_decide_eq_true
      (List.all_eq_true.mp checked.2.2.1 (i,j) ((both i j).mpr h)),
    ⟨z,y,⟨valid.2 _ hz,valid.2 _ hy,dis,lt⟩,e⟩⟩

end MathProof.W53.EdgeTable
