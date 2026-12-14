module
public import MathProof.W53Projection
public import MathProof.W53Census
import all MathProof.W53Projection
import all MathProof.W53Census
import all MathProof.W53Mask
import all MathProof.W53

/-!
# An executable specification of the compact search

Site numbers are 1-based. This specification tests a list by searching
for an omitted high-scoring set. It uses ordinary lists and recursion,
with no mutable arrays, machine words or cached scores. The actual long
runs use optimized external implementations.
-/

public section
namespace MathProof.W53.Search
open Mask Census

def selected (xs : List Nat) : Sites := fun i => xs.contains i
def code (s : Sites) := encode s 171
def clean (s : Sites) := noTriples (code s)

theorem clean_spec {s : Sites} : clean s = true ↔ freeSet s := by
  constructor
  · intro h
    apply inside_free _ (free_decode (x := code s) h)
    intro i hi le si
    simp only [decode,code,encode_spec,Nat.sub_add_cancel hi,si,and_true]
    omega
  · intro hs
    apply List.all_eq_true.mpr
    intro j hj
    apply decide_eq_true
    apply Nat.eq_of_testBit_eq
    intro a
    simp only [Nat.zero_testBit,Nat.testBit_and,Nat.testBit_shiftRight]
    apply Bool.eq_false_iff.mpr
    intro bad
    simp only [Bool.and_eq_true,code,encode_spec] at bad
    obtain ⟨⟨⟨_,left⟩,⟨_,middle⟩⟩,last,right⟩ := bad
    have tr := hs (a+1) (j+1) (by omega) (by omega) (by omega) left
    rw [show a+1+(j+1) = j+1+a+1 by omega,
        show a+1+2*(j+1) = 2*(j+1)+a+1 by omega] at tr
    exact Bool.eq_false_iff.mp (tr middle) right

theorem same_code {x y : Sites} (xy : inside x y) (yx : inside y x) : code x = code y := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [code,code,encode_spec,encode_spec]
  exact ⟨fun h => ⟨h.1,xy (i+1) (by omega) h.1 h.2⟩,
    fun h => ⟨h.1,yx (i+1) (by omega) h.1 h.2⟩⟩

theorem flip_inside {x y : Sites} (sub : inside x y) : inside (flip x) (flip y) := by
  intro i hi le
  simp only [flip, ite_eq_left (show i ≤ 172 by omega)]
  exact sub _ (by omega) (by omega)

def partialSum (v : List Nat) (s : Sites) : Nat → Nat
  | 0 => 0
  | n+1 => partialSum v s n + if s (n+1) then v[n]?.getD 0 else 0

def mirror (v : List Nat) : Prop :=
  ∀ i : Fin 171, v[i.val]?.getD 0 = v[170-i.val]?.getD 0

theorem sum_spec {v : List Nat} (len : v.length = 171) (s : Sites) :
    mass v s = partialSum v s 171 := by
  have aux (n : Nat) (hn : n ≤ v.length) :
      mass v s = partialSum v s n + amount (fun i => s (i+1)) n (v.drop n) := by
    induction n with
    | zero => simp [mass, partialSum]
    | succ n ih =>
      specialize ih (Nat.le_of_succ_le hn)
      rw [List.drop_eq_getElem_cons (show n < v.length from hn), amount] at ih
      rw [partialSum, List.getElem?_eq_getElem (show n < v.length from hn),Nat.add_assoc]
      exact ih
  simpa only [List.drop_eq_nil_of_le (Nat.le_of_eq len), amount, Nat.add_zero] using
    aux 171 (Nat.le_of_eq len.symm)

theorem reflected {v : List Nat} (len : v.length = 171) (symm : mirror v) (s : Sites) :
    mass v (flip s) = mass v s := by
  rw [sum_spec len,sum_spec len]
  have inv (n : Nat) (hn : n ≤ 171) :
      partialSum v (flip s) n + partialSum v s (171-n) = partialSum v s 171 := by
    induction n with
    | zero => exact Nat.zero_add _
    | succ n ih =>
      specialize ih (by omega)
      have e : 171-n = (170-n)+1 := by omega
      rw [e,partialSum] at ih
      have eq : v[n]?.getD 0 = v[170-n]?.getD 0 := symm ⟨n,hn⟩
      rw [partialSum,flip, ite_eq_left (show n+1 ≤ 172 by omega),eq,
        show 172-(n+1) = 170-n+1 by omega, show 171-(n+1) = 170-n by omega]
      omega
  have endEq := inv 171 (by decide)
  rw [Nat.sub_self,show partialSum v s 0 = 0 from rfl,Nat.add_zero] at endEq
  exact endEq

theorem mono {v : List Nat} (len : v.length = 171) {s t : Sites}
    (incl : inside s t) : mass v s ≤ mass v t := by
  rw [sum_spec len,sum_spec len]
  have aux (n : Nat) (hn : n ≤ 171) : partialSum v s n ≤ partialSum v t n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      specialize ih (by omega)
      have := incl (n+1) (by omega) hn
      simp only [partialSum]
      grind
  exact aux 171 (by decide)

theorem split_cost {v : List Nat} (len : v.length = 171) {s a b : Sites}
    (sub : inside s (union a b)) :
    mass v s ≤ mass v (meet s a) + mass v (meet s b) := by
  rw [sum_spec len,sum_spec len,sum_spec len]
  have aux (n : Nat) (hn : n ≤ 171) :
      partialSum v s n ≤ partialSum v (meet s a) n + partialSum v (meet s b) n := by
    induction n with
    | zero => exact Nat.le_refl 0
    | succ n ih =>
      specialize ih (by omega)
      have := sub (n+1) (by omega) hn
      simp only [partialSum,meet,union] at *
      grind
  exact aux 171 (by decide)

theorem first (s a : Sites) : inside (meet s a) s := by
  simp only [inside,meet,Bool.and_eq_true]
  grind

theorem other (s a : Sites) : inside (meet s a) a := by
  simp only [inside,meet,Bool.and_eq_true]
  grind

/-- The full block is usable if clean. Otherwise take the best bound
over all one-point deletions. Cutting this recursion short and scoring
the whole block still gives an upper bound. -/
def best (v : List Nat) : Nat → List Nat → Nat
  | 0, xs => mass v (selected xs)
  | fuel+1, xs =>
    if clean (selected xs) then mass v (selected xs)
    else (xs.map fun i => best v fuel (xs.filter (· != i))).foldr max 0

theorem max_bound {xs : List Nat} {a : Nat} (mem : a ∈ xs) :
    a ≤ xs.foldr max 0 := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp mem with e | b
    · exact e.symm ▸ Nat.le_max_left _ _
    · exact Nat.le_trans (ih b) (Nat.le_max_right _ _)

theorem best_bound {v : List Nat} (len : v.length = 171) (fuel : Nat)
    (xs : List Nat) {t : Sites} (free : freeSet t) (incl : inside t (selected xs)) :
    mass v t ≤ best v fuel xs := by
  induction fuel generalizing xs with
  | zero => exact mono len incl
  | succ fuel ih =>
    rw [best]
    split
    · exact mono len incl
    next dirty =>
      have miss : ∃ i ∈ xs, t i ≠ true := by
        apply Decidable.byContradiction
        intro contra
        apply dirty
        apply clean_spec.mpr
        apply inside_free _ free
        intro i _ _ h
        exact Decidable.byContradiction fun no =>
          contra ⟨i, by simpa [selected] using h, no⟩
      obtain ⟨j,hj,bad⟩ := miss
      have covered : inside t (selected (xs.filter (· != j))) := by
        intro i pos lim hit
        have mem := incl i pos lim hit
        have neq : i ≠ j := fun e => bad (e ▸ hit)
        simp [selected] at mem ⊢
        exact ⟨mem,neq⟩
      exact Nat.le_trans (ih _ covered) (max_bound (List.mem_map_of_mem (f := fun i =>
        best v fuel (xs.filter (· != i))) hj))

/-- Split by the 0-based projection coordinate. This works for any list
of boundaries and uses every remaining position in some block. -/
def blocks (v : List Nat) : List Nat → List Nat → Nat
  | [], xs => best v 15 xs
  | b :: bs, xs =>
    best v 15 (xs.filter fun i => decide ((i-1)/2 < b)) +
      blocks v bs (xs.filter fun i => decide (b ≤ (i-1)/2))

theorem blocks_bound {v : List Nat} (len : v.length = 171) (bs xs : List Nat)
    {t : Sites} (free : freeSet t) (incl : inside t (selected xs)) :
    mass v t ≤ blocks v bs xs := by
  induction bs generalizing t xs with
  | nil => exact best_bound len 15 xs free incl
  | cons b bs ih =>
    let a := selected (xs.filter fun i => decide ((i-1)/2 < b))
    let c := selected (xs.filter fun i => decide (b ≤ (i-1)/2))
    have both : inside t (union a c) := by
      intro i pos lim hit
      have mem := incl i pos lim hit
      simp [a,c,selected,union] at mem ⊢
      exact Or.imp (fun lo => ⟨mem,lo⟩) (fun hi => ⟨mem,hi⟩) (Nat.lt_or_ge _ _)
    exact Nat.le_trans (split_cost len both) (Nat.add_le_add
      (best_bound len 15 _ (inside_free (first t a) free) (other t a))
      (ih _ (inside_free (first t c) free) (other t c)))

def remaining (s : Sites) (xs : List Nat) :=
  xs.filter fun i => clean (put s i)

def estimate (v : List Nat) (s : Sites) (xs : List Nat) :=
  mass v s + blocks v [14,28,43,58,72] (remaining s xs)

theorem estimate_bound {v : List Nat} (len : v.length = 171) {s t : Sites}
    {xs : List Nat} (safe : freeSet t) (sub : inside s t)
    (room : inside t (union s (selected xs))) : mass v t ≤ estimate v s xs := by
  let r := selected (remaining s xs)
  have sub' : inside t (union s r) := by
    intro i pos lim hit
    have avail := room i pos lim hit
    have allowed := clean_spec.mpr (inside_free (put_inside sub hit) safe)
    simp [r,selected,remaining,union,allowed] at avail ⊢
    exact avail
  exact Nat.le_trans (split_cost len sub') (Nat.add_le_add (mono len (other t s))
    (blocks_bound len _ _ (inside_free (first t r) safe) (other t r)))

/-- Enumerate by taking or skipping the first available site. Following
all skip steps tests the current selection even when not maximal. -/
def visit (v : List Nat) (cut : Nat) (ok : Sites → Bool) : Sites → List Nat → Bool
  | s, [] => decide (mass v s < cut) || ok s
  | s, i :: xs =>
    if estimate v s (i :: xs) < cut then true
    else (!clean (put s i) || visit v cut ok (put s i) xs) && visit v cut ok s xs

theorem visited {v : List Nat} (len : v.length = 171) {cut : Nat} {ok : Sites → Bool}
    {s t : Sites} {xs : List Nat} (pass : visit v cut ok s xs = true)
    (safe : freeSet t) (high : cut ≤ mass v t) (sub : inside s t)
    (room : inside t (union s (selected xs))) :
    ∃ u, inside t u ∧ inside u t ∧ ok u = true := by
  induction xs generalizing s with
  | nil =>
    have finish : inside t s := by simpa [inside,union,selected] using room
    have score := Nat.le_trans high (mono len finish)
    exact ⟨s,finish,sub,((Bool.or_eq_true _ _).mp pass).resolve_left
      (fun small => Nat.not_lt_of_ge score (of_decide_eq_true small))⟩
  | cons i xs ih =>
    have ub := Nat.le_trans high (estimate_bound len safe sub room)
    rw [visit,ite_eq_right (Nat.not_lt_of_ge ub)] at pass
    obtain ⟨take,skip⟩ := (Bool.and_eq_true _ _).mp pass
    by_cases hit : t i = true
    · have includePoint := put_inside sub hit
      have good := clean_spec.mpr (inside_free includePoint safe)
      rw [good,Bool.not_true,Bool.false_or] at take
      apply ih take includePoint
      simp [inside,union,selected,put] at room ⊢
      grind
    · apply ih skip sub
      simp [inside,union,selected] at room ⊢
      grind

def axis (r : Bool) : Sites := fun i => decide (i%2 = (if r then 0 else 1))
def positions (r : Bool) : List Nat :=
  let k := if r then 1 else 0
  ((List.range 43).flatMap fun d =>
    [site k (42-d), site k (43+d)]).filter (fun i => decide (i ≤ 171))

theorem included (r : Bool) : inside (axis r) (selected (positions r)) := by
  intro i pos lim h
  simp only [selected,positions,List.contains_iff_mem,List.mem_filter,
    List.mem_flatMap,List.mem_range, List.mem_cons, List.not_mem_nil, or_false,
    decide_eq_true_eq]
  refine ⟨?_,lim⟩
  by_cases near : (i-1)/2 ≤ 42
  · refine ⟨42-((i-1)/2),by omega,Or.inl ?_⟩
    cases r <;> simp [site,axis] at * <;> omega
  · refine ⟨((i-1)/2)-43,by omega,Or.inr ?_⟩
    cases r <;> simp [site,axis] at * <;> omega

theorem parity_flip (r : Bool) (s : Sites) :
    meet (flip s) (axis r) = flip (meet s (axis r)) := by
  funext i
  by_cases le : i ≤ 172
  · have same : (172-i)%2 = i%2 := by omega
    simp [meet,axis,flip,le,same]
  · simp [meet,flip,le]

theorem one_of_two (r : Bool) (i : Nat) : axis r i = true ∨ axis (!r) i = true := by
  cases r <;> simp [axis] <;> omega

def compressed (r : Bool) (x : Nat) : Nat :=
  if r then evenMask (decode x) else oddMask (decode x)

def north (r : Bool) (s : Sites) : Prop :=
  compressed r (code s) ≤ compressed r (code (flip s))

theorem direction {v : List Nat} (len : v.length = 171) (symm : mirror v)
    {s : Sites} (high : 5981 ≤ mass v s) :
    ∃ r : Bool, ∃ t, (t = s ∨ t = flip s) ∧
      2991 ≤ mass v (meet t (axis r)) ∧ north r (meet t (axis r)) := by
  have room : inside s (union (axis false) (axis true)) :=
    fun i _ _ _ => (Bool.or_eq_true _ _).mpr (one_of_two false i)
  have both := split_cost len room
  have large : ∃ r, 2991 ≤ mass v (meet s (axis r)) := by
    by_cases h : 2991 ≤ mass v (meet s (axis false))
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  obtain ⟨r,score⟩ := large
  rcases Nat.le_total (compressed r (code (meet s (axis r))))
      (compressed r (code (flip (meet s (axis r))))) with e|e
  · exact ⟨r,s,Or.inl rfl,score,e⟩
  · refine ⟨r,flip s,Or.inr rfl,?_⟩
    rw [parity_flip,reflected len symm,north,flip_twice]
    exact ⟨score,e⟩

def record (masks : List Nat) (s : Sites) :=
  masks.contains (code s) && masks.contains (code (flip s))

def extend (v masks : List Nat) (r : Bool) (s : Sites) :=
  decide (compressed r (code (flip s)) < compressed r (code s)) ||
    visit v 5981 (record masks) s (positions (!r))

def inspectAxis (v masks : List Nat) (r : Bool) :=
  visit v 2991 (extend v masks r) (fun _ => false) (positions r)

def scan (v masks : List Nat) :=
  inspectAxis v masks false && inspectAxis v masks true

theorem hit {v masks : List Nat} {r : Bool} {s : Sites} (len : v.length = 171)
    (pass : inspectAxis v masks r = true) (safe : freeSet s) (high : 5981 ≤ mass v s)
    (big : 2991 ≤ mass v (meet s (axis r))) (chosen : north r (meet s (axis r))) :
    code s ∈ masks ∧ code (flip s) ∈ masks := by
  have incl := first s (axis r)
  have room : inside (meet s (axis r)) (union (fun _ => false) (selected (positions r))) := by
    intro i pos lim h
    exact (Bool.or_eq_true _ _).mpr
      (Or.inr (included r i pos lim (other s (axis r) i pos lim h)))
  obtain ⟨a,into,outof,next⟩ := visited len pass (inside_free incl safe) big
    (by simp [inside]) room
  have eligible : north r a := by
    unfold north
    rw [same_code outof into, same_code (flip_inside outof) (flip_inside into)]
    exact chosen
  have proceed := ((Bool.or_eq_true _ _).mp next).resolve_left
    (fun e => Nat.not_lt_of_ge eligible (of_decide_eq_true e))
  have subset : inside a s := fun i pos lim e => incl i pos lim (outof i pos lim e)
  have allowed : inside s (union a (selected (positions (!r)))) := by
    intro i pos lim e
    apply (Bool.or_eq_true _ _).mpr
    exact (one_of_two r i).imp
      (fun h => into i pos lim ((Bool.and_eq_true _ _).mpr ⟨e,h⟩))
      (included (!r) i pos lim)
  obtain ⟨b,xy,yx,ok⟩ := visited len proceed safe high subset allowed
  rw [same_code xy yx, same_code (flip_inside xy) (flip_inside yx)]
  simpa only [record,Bool.and_eq_true,List.contains_iff_mem] using ok

theorem coverage {v masks : List Nat} (len : v.length = 171) (symm : mirror v)
    (pass : scan v masks = true) : covers v 5980 masks := by
  intro s hs high
  obtain ⟨r,t,eq,big,chosen⟩ := direction len symm (s := s) high
  have run : inspectAxis v masks r = true := by
    cases r
    · exact ((Bool.and_eq_true _ _).mp pass).1
    · exact ((Bool.and_eq_true _ _).mp pass).2
  refine ⟨code s,?_,encode_spec s 171⟩
  rcases eq with rfl | rfl
  · exact (hit len run hs high big chosen).1
  · have enough : 5981 ≤ mass v (flip s) := by rw [reflected len symm]; exact high
    have got := (hit len run (flip_free hs) enough big chosen).2
    rwa [flip_twice] at got

theorem certification (v masks : List Nat) (symm : mirror v)
    (checked : Mask.check v 5980 masks = true) (pass : scan v masks = true) :
    covers v 5980 masks ∧ ∀ n : Nat, feasible n ↔ n < 171 :=
  let len := of_decide_eq_true ((Bool.and_eq_true _ _).mp checked).1
  let all := coverage len symm pass
  ⟨all,Mask.classification _ _ _ all checked⟩

private theorem max_attained {xs : List Nat} (ne : xs ≠ []) :
    xs.foldr max 0 ∈ xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.foldr_cons]
    by_cases h : ys.foldr max 0 ≤ y
    · rw [Nat.max_eq_left h]
      exact List.mem_cons_self
    · have nonempty : ys ≠ [] := by
        intro e
        rw [e,List.foldr_nil] at h
        omega
      rw [Nat.max_eq_right (by omega)]
      exact List.mem_cons_of_mem _ (ih nonempty)

/-- At a full block's recursion depth the bound is attained. This also
identifies the value obtained by tabulating the recurrence bottom up. -/
theorem best_attained (v : List Nat) (fuel : Nat) (xs : List Nat) (len : xs.length ≤ fuel) :
    ∃ t, freeSet t ∧ inside t (selected xs) ∧ mass v t = best v fuel xs := by
  have empty : freeSet (selected []) := by simp [freeSet,selected]
  induction fuel generalizing xs with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero (by omega : xs.length = 0)
    subst xs
    exact ⟨_,empty,fun _ _ _ h => h,rfl⟩
  | succ fuel ih =>
    rw [best]
    split
    next h => exact ⟨_,clean_spec.mp h,fun _ _ _ a => a,rfl⟩
    next dirty =>
      have nonempty : xs ≠ [] := fun e => dirty (e.symm ▸ clean_spec.mpr empty)
      let g := fun i => best v fuel (xs.filter (· != i))
      obtain ⟨j,mem,eq⟩ := List.mem_map.mp (max_attained
        (show xs.map g ≠ [] by simpa using nonempty))
      have smaller : (xs.filter (· != j)).length < xs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨j,mem,by simp⟩
      obtain ⟨s,free,incl,total⟩ := ih (xs.filter (· != j)) (by omega)
      refine ⟨s,free,?_,total.trans eq⟩
      intro i pos lim hit
      have u := incl i pos lim hit
      simp [selected] at u ⊢
      exact u.1

/-! The next checks concern the separate fixed-width formulas in the
third implementation. Taking a remainder models unsigned truncation.
Its lists store 0-based coordinates within a single parity. -/

def gather (xs : List Nat) (word : Nat → Nat) : Nat :=
  xs.foldr (fun i acc => word i ||| acc) 0

theorem gather_spec (xs : List Nat) (word : Nat → Nat) (k : Nat) :
    (gather xs word).testBit k = true ↔ ∃ i ∈ xs, (word i).testBit k = true := by
  induction xs with
  | nil => simp [gather]
  | cons i xs ih =>
    change (word i ||| gather xs word).testBit k = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih]
    simp only [List.mem_cons]
    grind

def low (xs : List Nat) :=
  (gather (xs.filter fun i => decide (i < 43)) fun i => 2^(2*(i%43)+1)) % 2^128

def high (xs : List Nat) :=
  (gather (xs.filter fun i => decide (43 ≤ i)) fun i => 2^(2*(i%43)+1)) % 2^128

/-- Removing other Y endpoints upon choosing Y[j]. -/
def excluded (r : Nat) (xs : List Nat) (j : Nat) :=
  let off := j+2-2*r
  ((low xs >>> off) ||| (high xs <<< (86-off))) % 2^128

theorem excluded_spec (r : Nat) (xs : List Nat) (j k : Nat)
    (hr : r ≤ 1) (valid : ∀ i ∈ xs, i < 86-r) (hj : j < 85+r) (hk : k < 85+r) :
    (excluded r xs j).testBit k = true ↔
      ∃ i ∈ xs, site (1-r) j + site (1-r) k = 2 * site r i := by
  simp only [excluded,low,high,Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    gather_spec,List.mem_filter,Nat.testBit_two_pow,site]
  constructor
  · rintro ⟨_,⟨_,i,⟨mem,small⟩,e⟩|⟨_,_,i,⟨mem,large⟩,e⟩⟩
    · exact ⟨i,mem,by omega⟩
    · have := valid i mem
      exact ⟨i,mem,by omega⟩
  · rintro ⟨i,mem,e⟩
    have := valid i mem
    refine ⟨by omega,?_⟩
    by_cases h : i < 43
    · exact Or.inl ⟨by omega,i,⟨mem,h⟩,by omega⟩
    · exact Or.inr ⟨by omega,by omega,i,⟨mem,by omega⟩,by omega⟩

def packedOdd (xs : List Nat) :=
  (gather (xs.filter fun i => decide (i%2 = 1)) fun i => 2^(i/2)) % 2^64

/-- Removing Y midpoints before the second pass. -/
def midpoints (r : Nat) (xs : List Nat) :=
  (gather (xs.filter fun i => decide (i%2 = 0))
    fun i => packedOdd xs <<< (i/2+r)) % 2^128

theorem midpoints_spec (r : Nat) (xs : List Nat) (k : Nat)
    (hr : r ≤ 1) (valid : ∀ i ∈ xs, i < 86-r) (hk : k < 85+r) :
    (midpoints r xs).testBit k = true ↔
      ∃ i ∈ xs, ∃ j ∈ xs, i%2 = 0 ∧ j%2 = 1 ∧
        site r i + site r j = 2 * site (1-r) k := by
  simp only [midpoints,packedOdd,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq,gather_spec,List.mem_filter,Nat.testBit_two_pow,site]
  constructor
  · rintro ⟨_,i,⟨mem,even⟩,le,_,j,⟨hit,odd⟩,e⟩
    exact ⟨i,mem,j,hit,even,odd,by omega⟩
  · rintro ⟨i,mem,j,hit,even,odd,e⟩
    have := valid j hit
    exact ⟨by omega,i,⟨mem,even⟩,by omega,by omega,j,⟨hit,odd⟩,by omega⟩

def layer (r : Nat) (xs : List Nat) := selected (xs.map (site r))

theorem endpoints_failed {s : Sites} (free : freeSet s) {a b c : Nat}
    (pos : 0 < a) (last : b ≤ 171) (smaller : a < b) (mid : a+b=2*c)
    (left : s a = true) (right : s b = true) (center : s c = true) : False := by
  have stop := free a (c-a) pos (by omega) (by omega) left
  rw [show a+(c-a)=c by omega, show a+2*(c-a)=b by omega] at stop
  exact Bool.eq_false_iff.mp (stop center) right

theorem no_midpoint {s : Sites} (free : freeSet s) {a b c : Nat}
    (ha : 0 < a ∧ a ≤ 171) (hb : 0 < b ∧ b ≤ 171) (ne : a ≠ b)
    (mid : a+b=2*c) (left : s a = true) (right : s b = true) (center : s c = true) :
    False := by
  rcases Nat.lt_or_gt_of_ne ne with e|e
  · exact endpoints_failed free ha.1 hb.2 e mid left right center
  · exact endpoints_failed free hb.1 ha.2 e (by omega) right left center

theorem layer_spec (r : Nat) (xs : List Nat) (i : Nat) :
    layer r xs i = true ↔ ∃ j ∈ xs, site r j = i := by
  simp [layer,selected]

theorem bounds {r i : Nat} (hr : r ≤ 1) (hi : i < 86-r) :
    0 < site r i ∧ site r i ≤ 171 := by unfold site; omega

/-- The two bit operations, together with the within-axis tests,
characterize the progression-free unions exactly. -/
theorem mixed_iff (r : Nat) (xs ys : List Nat) (hr : r ≤ 1)
    (xok : ∀ i ∈ xs, i < 86-r) (yok : ∀ i ∈ ys, i < 85+r) :
    freeSet (union (layer r xs) (layer (1-r) ys)) ↔
      freeSet (layer r xs) ∧ freeSet (layer (1-r) ys) ∧
      (∀ k ∈ ys, (midpoints r xs).testBit k = false) ∧
      (∀ j ∈ ys, ∀ k ∈ ys, (excluded r xs j).testBit k = false) := by
  have left (i : Nat) (m : i ∈ xs) : layer r xs (site r i) = true :=
    (layer_spec _ _ _).mpr ⟨i,m,rfl⟩
  have right (i : Nat) (m : i ∈ ys) : layer (1-r) ys (site (1-r) i) = true :=
    (layer_spec _ _ _).mpr ⟨i,m,rfl⟩
  constructor
  · intro good
    have ax (i : Nat) (m : i ∈ xs) : union (layer r xs) (layer (1-r) ys) (site r i) = true :=
      (Bool.or_eq_true _ _).mpr (Or.inl (left i m))
    have ay (i : Nat) (m : i ∈ ys) : union (layer r xs) (layer (1-r) ys) (site (1-r) i) = true :=
      (Bool.or_eq_true _ _).mpr (Or.inr (right i m))
    refine ⟨inside_free (fun _ _ _ h => (Bool.or_eq_true _ _).mpr (Or.inl h)) good,
      inside_free (fun _ _ _ h => (Bool.or_eq_true _ _).mpr (Or.inr h)) good,?_,?_⟩
    · intro k hk
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨i,hi,j,hj,ev,od,middle⟩ := (midpoints_spec r xs k hr xok (yok k hk)).mp hit
      exact no_midpoint good (bounds hr (xok i hi)) (bounds hr (xok j hj))
        (by unfold site; omega) middle (ax i hi) (ax j hj) (ay k hk)
    · intro j hj k hk
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨i,hi,middle⟩ := (excluded_spec r xs j k hr xok (yok j hj) (yok k hk)).mp hit
      have bd (z : Nat) (hz : z ∈ ys) : 0 < site (1-r) z ∧ site (1-r) z ≤ 171 :=
        bounds (by omega) (by have := yok z hz; omega)
      exact no_midpoint good (bd j hj) (bd k hk) (by unfold site at *; omega)
        middle (ay j hj) (ay k hk) (ax i hi)
  · rintro ⟨xf,yf,p,q⟩ a d ha hd lim l m
    apply Bool.eq_false_iff.mpr
    intro z
    simp only [union,Bool.or_eq_true] at l m z
    rcases l with l|l <;> rcases z with z|z
    · rcases m with m|m
      · exact Bool.eq_false_iff.mp (xf a d ha hd lim l m) z
      · obtain ⟨i,hi,l'⟩ := (layer_spec _ _ _).mp l
        obtain ⟨j,hj,z'⟩ := (layer_spec _ _ _).mp z
        obtain ⟨k,hk,m'⟩ := (layer_spec _ _ _).mp m
        apply Bool.eq_false_iff.mp (p k hk)
        apply (midpoints_spec r xs k hr xok (yok k hk)).mpr
        unfold site at *
        by_cases e : i%2=0
        · exact ⟨i,hi,j,hj,e,by omega,by omega⟩
        · exact ⟨j,hj,i,hi,by omega,by omega,by omega⟩
    · obtain ⟨i,hi,l'⟩ := (layer_spec _ _ _).mp l
      obtain ⟨j,hj,z'⟩ := (layer_spec _ _ _).mp z
      unfold site at *
      omega
    · obtain ⟨i,hi,l'⟩ := (layer_spec _ _ _).mp l
      obtain ⟨j,hj,z'⟩ := (layer_spec _ _ _).mp z
      unfold site at *
      omega
    · rcases m with m|m
      · obtain ⟨j,hj,l'⟩ := (layer_spec _ _ _).mp l
        obtain ⟨k,hk,z'⟩ := (layer_spec _ _ _).mp z
        obtain ⟨i,hi,m'⟩ := (layer_spec _ _ _).mp m
        apply Bool.eq_false_iff.mp (q j hj k hk)
        apply (excluded_spec r xs j k hr xok (yok j hj) (yok k hk)).mpr
        exact ⟨i,hi,by omega⟩
      · exact Bool.eq_false_iff.mp (yf a d ha hd lim l m) z

/-! Tiny positive and negative regressions. A block on {1,2,3}
can score 2, whereas {1,3,4} is free. Omitting even the nonmaximal
subset {1,4} (mask 9) must be detected. -/
def unitTest (xs masks : List Nat) : Bool :=
  visit (List.replicate 171 1) 2 (fun s => masks.contains (code s)) (fun _ => false) xs

set_option maxRecDepth 10000
set_option maxHeartbeats 5000000
theorem regression :
    unitTest [1,2,3] [3,5,6] = true ∧ unitTest [1,2,3] [3,6] = false ∧
    unitTest [1,3,4] [5,9,12,13] = true ∧ unitTest [1,3,4] [5,12,13] = false :=
  by decide +kernel

end MathProof.W53.Search
