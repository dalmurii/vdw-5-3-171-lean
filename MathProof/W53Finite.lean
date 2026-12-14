module
public import MathProof.W53Coverage
import all MathProof.W53Coverage
public import MathProof.W53Workers
import all MathProof.W53Workers
public import MathProof.W53Compact
import all MathProof.W53Compact
public import MathProof.W53Search
import all MathProof.W53Search
public import MathProof.W53Census
import all MathProof.W53Census
public import MathProof.W53Mask
import all MathProof.W53Mask
public import MathProof.W53
import all MathProof.W53

/-!
# Counting functions on a finite interval

The three indices below are zero-based. The library predicates on
natural numbers use indices starting at one.
-/

public section
namespace MathProof.W53.Finite

set_option Elab.async false
set_option maxHeartbeats 1250000
set_option maxRecDepth 8000

def good (A : Fin 171 → Bool) : Prop :=
  (∀ i j k : Fin 171, i.val < j.val → j.val < k.val → i.val + k.val = 2*j.val →
    A i = true → A j = true → A k = false) ∧
  5981 ≤ ((List.finRange 171).map (fun i =>
    if A i then Small.values[i.val]?.getD 0 else 0)).sum

def choose (n : Nat) : Prop :=
  ∃ f : Fin n → Fin 171 → Bool, (∀ i, good (f i)) ∧ (∀ i j, f i = f j → i = j)

def forced (n : Nat) : Prop :=
  ∀ c : Fin n → Fin 5, ∃ i j k : Fin n,
    i.val < j.val ∧ j.val < k.val ∧ i.val + k.val = 2*j.val ∧ c i = c j ∧ c j = c k

variable {n : Nat} {α : Type}

def restrict (m : Nat) (f : Nat → α) : Fin m → α := fun i => f (i.val+1)

def extend (fallback : α) (f : Fin n → α) : Nat → α :=
  fun j => if h : j-1 < n then f ⟨j-1,h⟩ else fallback

theorem back (fallback : α) (f : Fin n → α) : restrict n (extend fallback f) = f := by
  funext i
  simp [restrict,extend,i.isLt]

theorem progressions (s : Nat → α) (P : α → α → α → Prop) :
    (∀ i j k : Fin n, i.val < j.val → j.val < k.val → i.val + k.val = 2*j.val →
      P (restrict n s i) (restrict n s j) (restrict n s k)) ↔
    (∀ a d : Nat, 0 < a → 0 < d → a+2*d ≤ n → P (s a) (s (a+d)) (s (a+2*d))) := by
  constructor
  · intro h a d pa pd last
    have v := h ⟨a-1,by omega⟩ ⟨a+d-1,by omega⟩ ⟨a+2*d-1,by omega⟩
      (by simp only; omega) (by simp only; omega) (by simp only; omega)
    simp only [restrict, Nat.sub_add_cancel pa, Nat.sub_add_cancel (by omega : 1 ≤ a+d),
      Nat.sub_add_cancel (by omega : 1 ≤ a+2*d)] at v
    exact v
  · intro h i j k ij jk mean
    have v := h (i.val+1) (j.val-i.val) (by omega) (by omega) (by omega)
    rw [show i.val+1+(j.val-i.val) = j.val+1 by omega,
      show i.val+1+2*(j.val-i.val) = k.val+1 by omega] at v
    exact v

theorem sum (s : Sites) (m : Nat) :
    ((List.finRange m).map (fun i =>
      if restrict m s i then Small.values[i.val]?.getD 0 else 0)).sum =
    Search.partialSum Small.values s m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.finRange_succ_last,List.map_append,List.sum_append,List.map_map,
      List.map_singleton,List.sum_singleton,Search.partialSum,← ih]
    rfl

theorem good_iff (s : Sites) :
    good (restrict 171 s) ↔ freeSet s ∧ 5980 < Mask.mass Small.values s := by
  unfold good
  rw [sum, Search.sum_spec (show Small.values.length = 171 from Engine.lenV)]
  exact and_congr (progressions (n := 171) s
    (fun x y z => x = true → y = true → z = false)) Iff.rfl

theorem forced_iff (n : Nat) : forced n ↔ ¬ feasible n := by
  constructor
  · rintro h ⟨s,free⟩
    obtain ⟨i,j,k,ij,jk,mean,eq₁,eq₂⟩ := h (restrict n s)
    exact (progressions (n := n) s (fun x y z => x = y → y ≠ z)).mpr free
      i j k ij jk mean eq₁ eq₂
  · intro bad c
    apply Classical.byContradiction
    intro no
    refine bad ⟨extend 0 c, (progressions (n := n) _ (fun x y z => x = y → y ≠ z)).mp ?_⟩
    rw [back]
    exact fun i j k ij jk mean eq₁ eq₂ => no ⟨i,j,k,ij,jk,mean,eq₁,eq₂⟩

def read (x : Nat) : Fin 171 → Bool := fun i => x.testBit i.val
def key (A : Fin 171 → Bool) : Nat := Search.code (extend false A)

theorem read_rep {x : Nat} {s : Sites} (rep : Mask.representsMask s x) :
    read x = restrict 171 s := by
  funext i
  apply Bool.eq_iff_iff.mpr
  exact (rep i.val).trans (and_iff_right i.isLt)

theorem read_key (A : Fin 171 → Bool) : read (key A) = A :=
  (read_rep (Census.encode_spec (extend false A) 171)).trans (back _ A)

theorem key_read {x : Nat} (h : Census.eligible Small.values 5980 x) :
    key (read x) = x := by
  obtain ⟨s,_,_,rep⟩ := h
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases pos : i < 171
  · exact congrFun (read_key (read x)) ⟨i,pos⟩
  · apply Bool.eq_iff_iff.mpr
    rw [key,Search.code,Census.encode_spec,rep]
    simp [pos]

theorem choose_of_list {xs : List Nat} (h : Census.family Small.values 5980 xs) :
    choose xs.length := by
  refine ⟨fun i => read xs[i.val],?_,?_⟩
  · intro i
    obtain ⟨s,free,high,rep⟩ := h.2 _ (List.getElem_mem i.isLt)
    change good (read xs[i.val])
    rw [read_rep rep]
    exact (good_iff _).mpr ⟨free,high⟩
  · intro i j eq
    have same : xs[i.val] = xs[j.val] := by
      have e := congrArg key eq
      rw [key_read (h.2 _ (List.getElem_mem i.isLt)),
          key_read (h.2 _ (List.getElem_mem j.isLt))] at e
      exact e
    have diff := List.pairwise_iff_getElem.mp h.1
    apply Fin.ext
    rcases Nat.lt_trichotomy i.val j.val with lt | e | gt
    · exact (diff i.val j.val i.isLt j.isLt lt same).elim
    · exact e
    · exact (diff j.val i.val j.isLt i.isLt gt same.symm).elim

theorem choose_iff (n : Nat) : choose n ↔ Census.atLeast Small.values 5980 n := by
  constructor
  · rintro ⟨f,valid,inj⟩
    refine ⟨List.ofFn (fun i => key (f i)),⟨?_,?_⟩,List.length_ofFn⟩
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj lt eq
      rw [List.getElem_ofFn hi,List.getElem_ofFn hj] at eq
      have same := congrArg read eq
      rw [read_key,read_key] at same
      have val := congrArg Fin.val (inj _ _ same)
      exact (Nat.ne_of_lt lt) val
    · intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      have v := valid i
      rw [← back false (f i),good_iff] at v
      exact ⟨_,v.1,v.2,Census.encode_spec _ 171⟩
  · rintro ⟨xs,valid,rfl⟩
    exact choose_of_list valid

theorem select_iff (all : Engine.complete) (n : Nat) : choose n ↔ n ≤ 728 := by
  rw [choose_iff]
  constructor
  · rintro ⟨xs,h,rfl⟩
    exact Engine.upper_bound all xs h
  · intro hn
    have cert := Census.checked_family Small.inspect_ok
    have le : n ≤ Small.masks.length := by rw [Small.size]; exact hn
    exact ⟨Small.masks.take n,⟨cert.1.sublist (List.take_sublist _ _),
      fun x hx => cert.2 x ((List.take_sublist _ _).subset hx)⟩,List.length_take_of_le le⟩

theorem mono_iff (all : Engine.complete) (n : Nat) : forced n ↔ 171 ≤ n := by
  rw [forced_iff,Engine.classify_all all]
  omega

theorem have_728 : choose 728 := (choose_iff _).mpr Small.by_count.1

theorem duplicate (all : Engine.complete) (f : Fin 729 → Fin 171 → Bool)
    (h : ∀ i, good (f i)) : ∃ i j, i ≠ j ∧ f i = f j := by
  apply Classical.byContradiction
  intro no
  have distinct : ∀ i j, f i = f j → i = j :=
    fun i j eq => Decidable.byContradiction fun ne => no ⟨i,j,ne,eq⟩
  have wrong := (select_iff all 729).mp ⟨f,h,distinct⟩
  omega

theorem certification :
    (∀ n : Nat, choose n ↔ Census.atLeast Small.values 5980 n) ∧
    (∀ n : Nat, forced n ↔ ¬ feasible n) ∧ choose 728 ∧
    (Engine.complete →
      (∀ n : Nat, choose n ↔ n ≤ 728) ∧
      (∀ f : Fin 729 → Fin 171 → Bool, (∀ i, good (f i)) → ∃ i j, i ≠ j ∧ f i = f j) ∧
      (∀ n : Nat, forced n ↔ 171 ≤ n)) :=
  ⟨choose_iff, forced_iff, have_728, fun all => ⟨select_iff all, duplicate all, mono_iff all⟩⟩

end MathProof.W53.Finite
