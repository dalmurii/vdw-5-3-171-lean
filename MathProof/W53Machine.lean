module
public import MathProof.W53Blocks
import all MathProof.W53Blocks
import all MathProof.W53Traversal
import all MathProof.W53Direct
import all MathProof.W53Shards
import all MathProof.W53Search
import all MathProof.W53Compact
import all MathProof.W53Projection
import all MathProof.W53Census
import all MathProof.W53Mask
import all MathProof.W53

/-!
# A packed, two-pass search for a missing heavy set

This specification follows the C search with paired 43-bit words, five
packed bound lookups, a list of previously selected points, incremental
scores and both candidate masks carried along the first pass. The two
table conditions are local. The total output bound is the large external
calculation. The theorem closed proves the local conditions for explicit
tables, leaving only that output count as a premise.
-/

public section
namespace MathProof.W53.Machine
open Mask Search Blocks
open Census (decode eligible family)
open Traversal (Worker index mix assign)

set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

def proper (r : Bool) (s : Arms) := fits s ∧ (r = true → s.right.testBit 42 = false)

def initial (r : Bool) : Arms := ⟨2^43-1, if r then 2^42-1 else 2^43-1⟩

theorem start (r : Bool) : proper r (initial r) := by
  cases r <;> unfold proper fits initial <;> decide +kernel

theorem start_all (r : Bool) : inside (axis r) (offered r (initial r)) := by
  intro i hi hi' h
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨h,?_⟩
  cases r <;> simp only [initial,Bool.false_eq_true,↓reduceIte,present] <;> split <;>
    simp only [Nat.testBit_two_pow_sub_one,decide_eq_true_eq] <;>
    simp [axis] at h <;> omega

def weight (s : Arms) := s.left + s.right

def least (s : Arms) := (List.range 43).find? (s.left ||| s.right).testBit

def pivot (s : Arms) (d : Nat) := if s.right.testBit d then 43+d else 42-d

def point (r : Bool) (s : Arms) (d : Nat) := 2*pivot s d + index r + 1

def pop (s : Arms) (d : Nat) : Arms :=
  if s.right.testBit d then ⟨s.left,s.right ^^^ 2^d⟩
  else ⟨s.left ^^^ 2^d,s.right⟩

theorem first_bit {s : Arms} {d : Nat} (yes : least s = some d) :
    (s.left.testBit d = true ∨ s.right.testBit d = true) ∧ d < 43 ∧
    (∀ j, j < d → (s.left ||| s.right).testBit j = false) := by
  simpa [least] using yes

theorem no_bit {s : Arms} {r} (none : least s = none) {i : Nat} (pos : 0 < i) (lim : i ≤ 171) :
    offered r s i = false := by
  have e := List.find?_eq_none.mp none
  have both (k : Nat) (hk : k < 43) : s.left.testBit k = false ∧ s.right.testBit k = false := by
    have no := e k (List.mem_range.mpr hk)
    simp only [Nat.testBit_or] at no
    grind
  unfold offered present
  split
  · rw [(both _ (by omega)).1, Bool.and_false]
  · rw [(both _ (by omega)).2, Bool.and_false]

theorem range_point {r s d} (hs : proper r s) (yes : least s = some d) :
    0 < point r s d ∧ point r s d ≤ 171 ∧ offered r s (point r s d) = true := by
  obtain ⟨on,lim,_⟩ := first_bit yes
  have pad := hs.2
  have small : pivot s d < 86 := by unfold pivot; split <;> omega
  have mid : present s (pivot s d) = true := by
    unfold pivot
    split
    next isRight =>
      simp [present,show ¬ 43+d ≤ 42 by omega, isRight]
    next isLeft =>
      simp [present,show 42-(42-d) = d by omega, on.resolve_right isLeft]
  have coord : (point r s d - 1)/2 = pivot s d := by
    cases r <;> simp [point,index] <;> omega
  have ax : axis r (point r s d) = true := by
    cases r <;> simp [axis,point,index] <;> omega
  refine ⟨by unfold point; omega, ?_, ?_⟩
  · cases r <;> simp [point,index,pivot] <;> grind
  · simp [offered,ax,coord,mid]

private theorem lower_word {w d : Nat} (h : w.testBit d = true) : w ^^^ 2^d < w := by
  have le : w ^^^ 2^d ≤ w := by
    apply Nat.le_of_testBit
    intro j
    simp only [Nat.testBit_xor,Nat.testBit_two_pow]
    grind
  apply Nat.lt_of_le_of_ne le
  intro eq
  have zero : (w ^^^ 2^d).testBit d = false := by simp [h]
  rw [eq,h] at zero
  contradiction

theorem pop_step {r s d} (hs : proper r s) (yes : least s = some d) :
    proper r (pop s d) ∧ weight (pop s d) < weight s := by
  have on := (first_bit yes).1
  obtain ⟨⟨l,h⟩,pad⟩ := hs
  unfold proper fits weight pop
  split
  next isRight =>
    have less := lower_word isRight
    refine ⟨⟨⟨l,Nat.lt_trans less h⟩,?_⟩,Nat.add_lt_add_left less _⟩
    intro a
    have ne : d ≠ 42 := by rintro rfl; simp [pad a] at isRight
    simp [pad a, Nat.testBit_two_pow_of_ne ne]
  next isLeft =>
    have less := lower_word (on.resolve_right isLeft)
    exact ⟨⟨⟨Nat.lt_trans less l,h⟩,pad⟩,Nat.add_lt_add_right less _⟩

theorem preserve {r : Bool} {s d i} (yes : least s = some d)
    (pos : 0 < i) (old : offered r s i = true) (ne : i ≠ point r s d) :
    offered r (pop s d) i = true := by
  rcases (Bool.and_eq_true _ _).mp old with ⟨a,bit⟩
  apply (Bool.and_eq_true _ _).mpr
  refine ⟨a,?_⟩
  have bd := (first_bit yes).2.1
  have xy : (i-1)/2 ≠ pivot s d := by
    cases r <;> simp [axis,point,index] at a ne <;> omega
  unfold pivot at xy
  unfold present at bit ⊢
  unfold pop
  split <;> split <;> simp only [Nat.testBit_xor,Nat.testBit_two_pow] <;> grind


theorem removed {r : Bool} {s d} (yes : least s = some d) :
    offered r (pop s d) (point r s d) = false := by
  have coord : (point r s d - 1)/2 = pivot s d := by
    cases r <;> simp [point,index] <;> omega
  have bd := (first_bit yes).2.1
  have on := (first_bit yes).1
  rw [offered,coord]
  suffices off : present (pop s d) (pivot s d) = false from by simp [off]
  unfold pop pivot
  split
  next rt =>
    simp [present,show ¬ 43+d ≤ 42 by omega,rt]
  next lt =>
    simp [present,show 42-(42-d) = d by omega,on.resolve_right lt]

/-- An unselected point is removed by a union of veto masks. The low
64 bits of XOR with all ones implement word complement in the C code. -/
def without (s f : Arms) : Arms :=
  ⟨s.left &&& (f.left ^^^ (2^64-1)), s.right &&& (f.right ^^^ (2^64-1))⟩

theorem smaller {r s} (h : proper r s) (f : Arms) :
    proper r (without s f) ∧ weight (without s f) ≤ weight s := by
  rcases h with ⟨⟨l,b⟩,pad⟩
  unfold proper fits weight without
  exact ⟨⟨⟨Nat.lt_of_le_of_lt Nat.and_le_left l,Nat.lt_of_le_of_lt Nat.and_le_left b⟩,
    fun hr => by simp [pad hr]⟩,Nat.add_le_add Nat.and_le_left Nat.and_le_left⟩

theorem stays {s f r i} (lim : i ≤ 171)
    (inS : offered r s i = true) (outF : offered r f i = false) :
    offered r (without s f) i = true := by
  simp only [offered,present,without] at inS outF ⊢
  split <;> simp only [Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow_sub_one] <;> grind

def merge (s t : Arms) : Arms := ⟨s.left ||| t.left, s.right ||| t.right⟩

theorem merge_bits (s t : Arms) (r : Bool) (i : Nat) :
    offered r (merge s t) i = (offered r s i || offered r t i) := by
  unfold offered present merge
  split <;> simp only [Nat.testBit_or] <;> grind

abbrev Bans := Bool → Nat → Nat → Arms

/-- A false negative in a ban table can enlarge the output, but a
false positive could drop a real solution, so we exclude the latter. -/
def justified (f : Bans) : Prop :=
  ∀ r i j k, 0 < i → i ≤ 171 → 0 < j → j ≤ 171 → 0 < k → k ≤ 171 →
    offered r (f r i j) k = true → Traversal.veto (fun z => decide (z=j)) i k

def barred (f : Bans) (r : Bool) (i : Nat) : List Nat → Arms
  | [] => ⟨0,0⟩
  | j :: js => merge (f r i j) (barred f r i js)

def validPath (xs : List Nat) := ∀ i ∈ xs, 0 < i ∧ i ≤ 171

theorem no_false_hit {f : Bans} (ok : justified f)
    {t : Sites} (free : freeSet t) {r i k} (ip : 0 < i) (il : i ≤ 171)
    (hit : t i = true) (kp : 0 < k) (kl : k ≤ 171) (hitk : t k = true)
    {xs} (valid : validPath xs) (sub : inside (selected xs) t) :
    offered r (barred f r i xs) k = false := by
  induction xs with
  | nil => simp [barred,offered,present]
  | cons j js ih =>
    obtain ⟨jp,jl⟩ := valid j List.mem_cons_self
    have hitj := sub j jp jl (by simp [selected])
    have rest : inside (selected js) t := by
      intro z a b hz
      exact sub z a b (by simp [selected] at hz ⊢; exact Or.inr hz)
    have newer := ih (fun x hx => valid x (List.mem_cons_of_mem _ hx)) rest
    rw [barred,merge_bits,newer,Bool.or_false]
    apply Bool.eq_false_iff.mpr
    intro denied
    obtain ⟨a,d,pa,pd,le,bad⟩ := ok r i j k ip il jp jl kp kl denied
    have avoid := free a d pa pd le
    simp only [decide_eq_true_eq] at bad
    grind

def prune (f : Bans) (r : Bool) (i : Nat) (xs : List Nat) (s : Arms) :=
  without s (barred f r i xs)

theorem survives {f : Bans} (ok : justified f)
    {t : Sites} (free : freeSet t) {r i k} (ip : 0 < i) (il : i ≤ 171) (hit : t i = true)
    {xs} (valid : validPath xs) (sub : inside (selected xs) t)
    (kp : 0 < k) (kl : k ≤ 171) (hitk : t k = true) {s} (old : offered r s k = true) :
    offered r (prune f r i xs s) k = true :=
  stays kl old (no_false_hit ok free ip il hit kp kl hitk valid sub)


structure State where
  a : Arms
  b : Arms
  xs : List Nat
  score : Nat
  depth : Nat
  hash : Nat

def price (v : List Nat) (i : Nat) := v[i-1]?.getD 0

theorem put_score {v : List Nat} (len : v.length = 171) (s : Sites) (i : Nat) :
    mass v (put s i) ≤ mass v s + price v i := by
  rw [sum_spec len,sum_spec len]
  have aux (n : Nat) : partialSum v (put s i) n ≤
      partialSum v s n + (if i ≤ n then price v i else 0) := by
    induction n with
    | zero => simp [partialSum]
    | succ n ih =>
      rw [partialSum,partialSum,put]
      by_cases eq : n+1 = i
      · subst i
        simp [price,show ¬ n+1 ≤ n by omega] at ih ⊢
        omega
      · simp only [eq,decide_false,Bool.or_false]
        simp only [show i ≤ n+1 ↔ i ≤ n by omega]
        omega
  have := aux 171
  split at this <;> omega

def taking (r : Bool) (v : List Nat) (f : Bans) (s : State) (d : Nat) : State :=
  let i := point r s.a d
  ⟨prune f r i s.xs (pop s.a d),prune f (!r) i s.xs s.b,
   i :: s.xs,s.score + price v i,s.depth - 1,
   if s.depth = 0 then s.hash else mix s.hash i⟩

def skipping (s : State) (d : Nat) : State := {s with a := pop s.a d}

/-- Only the first projection uses the second candidate mask. Use
the empty mask and an empty reserve target during the second search. -/
structure Live (v : List Nat) (r : Bool) (q : Nat) (t y : Sites) (s : State) : Prop where
  front : proper r s.a
  back : proper (!r) s.b
  path : validPath s.xs
  given : inside (selected s.xs) t
  space : inside t (union (selected s.xs) (offered r s.a))
  reserve : inside y (offered (!r) s.b)
  paid : mass v (selected s.xs) ≤ s.score
  light : s.depth = 0 ∨ s.score + (s.depth-1)*281 < q

theorem paths (xs : List Nat) (i : Nat) : selected (i :: xs) = put (selected xs) i := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [selected,put,or_comm]

variable {v : List Nat} {r : Bool} {q : Nat} {t y allSites : Sites} {f : Bans}
  {s : State} {d : Nat}

theorem skip (state : Live v r q t y s) (yes : least s.a = some d)
    (miss : t (point r s.a d) ≠ true) : Live v r q t y (skipping s d) := by
  refine ⟨(pop_step state.front yes).1,state.back,state.path,state.given,?_,
    state.reserve,state.paid,state.light⟩
  intro i ip il it
  apply (Bool.or_eq_true _ _).mpr
  exact ((Bool.or_eq_true _ _).mp (state.space i ip il it)).imp id
    (fun old => preserve yes ip old (fun e => miss (e ▸ it)))

theorem choose {f : Bans}
    (len : v.length = 171) (small : Shards.bounded v 281)
    (ok : justified f) (free : freeSet allSites)
    (left : inside t allSites) (right : inside y allSites)
    (state : Live v r q t y s) (yes : least s.a = some d)
    (hit : t (point r s.a d) = true) :
    Live v r q t y (taking r v f s d) := by
  let i := point r s.a d
  obtain ⟨ip,il,_⟩ := range_point state.front yes
  have mov {r : Bool} {k : Nat} := survives (r:=r) (k:=k) ok free ip il (left i ip il hit) state.path
    (fun k kp kl h => left k kp kl (state.given k kp kl h))
  have shift := pop_step state.front yes
  refine ⟨(smaller shift.1 _).1,(smaller state.back _).1,?_,?_,?_,?_,?_,?_⟩
  · intro z hz
    rcases List.mem_cons.mp hz with eq | old
    · subst z; exact ⟨ip,il⟩
    · exact state.path z old
  · rw [taking]
    simp only [paths]
    exact put_inside state.given hit
  · intro k kp kl mem
    simp only [taking,paths,union,put,Bool.or_eq_true,decide_eq_true_eq]
    rcases (Bool.or_eq_true _ _).mp (state.space k kp kl mem) with used | avail
    · exact Or.inl (Or.inl used)
    by_cases eq : k = i
    · exact Or.inl (Or.inr eq)
    · right
      exact mov kp kl (left k kp kl mem) (preserve yes kp avail eq)
  · intro k kp kl mem
    exact mov kp kl (right k kp kl mem) (state.reserve k kp kl mem)
  · simp only [taking,paths]
    exact Nat.le_trans (put_score len _ _) (Nat.add_le_add_right state.paid _)
  · have bound : price v i ≤ 281 := small ⟨i-1,by omega⟩
    have := state.light
    change s.depth-1 = 0 ∨ s.score + price v i + (s.depth-1-1)*281 < q
    omega

theorem descends (v : List Nat) (f : Bans) (good : proper r s.a)
    (yes : least s.a = some d) :
    weight (taking r v f s d).a < weight s.a ∧ weight (skipping s d).a < weight s.a := by
  have drop := pop_step good yes
  exact ⟨Nat.lt_of_le_of_lt (smaller drop.1 _).2 drop.2,drop.2⟩


/-- The output can inspect the selected sites, their score and the
other axis, but never depends on the remaining sites in the first mask. -/
abbrev Report := List Nat → Nat → Arms → List Nat

abbrev active (j : Worker) (s : State) := s.depth ≠ 0 ∨ assign s.hash = j

def emit (q : Nat) (out : Report) (j : Worker) (s : State) :=
  if s.depth = 0 ∧ assign s.hash = j ∧ q ≤ s.score then out s.xs s.score s.b else []

/-- Fuel is just the sum of the two numeric words of the first mask.
Every turn around the loop strictly decreases this measure. -/
def loop (r : Bool) (v : List Nat) (f : Bans) (tab : Table) (q : Nat)
    (out : Report) (j : Worker) : Nat → State → List Nat
  | 0, _ => []
  | n+1, s =>
    if active j s ∧ q ≤ s.score + upper s.a tab then
      match least s.a with
      | none => []
      | some d =>
        let u := taking r v f s d
        emit q out j u ++ loop r v f tab q out j n u ++
          loop r v f tab q out j n (skipping s d)
    else []

def walk (r : Bool) (v : List Nat) (f : Bans) (tab : Table) (q : Nat)
    (out : Report) (j : Worker) (s : State) :=
  emit q out j s ++ loop r v f tab q out j (weight s.a) s

def goal (v : List Nat) (r : Bool) (q : Nat) (t y : Sites) (out : Report) (x : Nat) :=
  ∀ s, Live v r q t y s → inside t (selected s.xs) → x ∈ out s.xs s.score s.b

theorem parent_active {f : Bans} {j : Worker} (h : active j (taking r v f s d)) :
    active j s := by
  unfold active at *
  by_cases eq : s.depth = 0
  · right
    simpa [taking,eq] using h
  · exact Or.inl eq

theorem terminal {out x} (len : v.length = 171) (want : goal v r q t y out x)
    (high : q ≤ mass v t) (state : Live v r q t y s) (none : least s.a = none) :
    x ∈ emit q out (assign s.hash) s := by
  have finish : inside t (selected s.xs) := by
    intro i p l hi
    have h := state.space i p l hi
    simpa [union,no_bit (r:=r) none p l] using h
  have ge := Nat.le_trans high (Nat.le_trans (mono len finish) state.paid)
  have done : s.depth = 0 := by
    have := state.light
    omega
  rw [emit,ite_eq_left (And.intro done (And.intro rfl ge))]
  exact want s state finish

/-- Following a fixed free target never loses the reserved second
projection, never prunes on score and always has an eligible owner. -/
theorem visit {tab : Table} {out x}
    (len : v.length = 171) (small : Shards.bounded v 281)
    (ok : justified f) (good : audited v r tab)
    (free : freeSet allSites) (left : inside t allSites) (right : inside y allSites)
    (high : q ≤ mass v t) (want : goal v r q t y out x) {n : Nat}
    (state : Live v r q t y s) (fuel : weight s.a ≤ n) :
    ∃ j, active j s ∧ x ∈ emit q out j s ++ loop r v f tab q out j n s := by
  induction n generalizing s with
  | zero =>
    have done : least s.a = none := by
      cases h : least s.a with
      | none => rfl
      | some d =>
        have := (pop_step state.front h).2
        omega
    exact ⟨assign s.hash,Or.inr rfl,List.mem_append_left _ (terminal len want high state done)⟩
  | succ n ih =>
    cases yes : least s.a with
    | none =>
      exact ⟨assign s.hash,Or.inr rfl,List.mem_append_left _ (terminal len want high state yes)⟩
    | some d =>
      have score : q ≤ s.score + upper s.a tab := by
        have u := safe len good state.front.1 (inside_free left free) state.space
        exact Nat.le_trans high (Nat.le_trans u (Nat.add_le_add_right state.paid _))
      have down := descends v f state.front yes
      by_cases hit : t (point r s.a d) = true
      · have next := choose len small ok free left right state yes hit
        obtain ⟨j,act,mem⟩ := ih next (by omega)
        have par := parent_active act
        refine ⟨j,par,?_⟩
        rw [loop,ite_eq_left (And.intro par score),yes]
        exact List.mem_append_right _ (List.mem_append_left _ mem)
      · obtain ⟨j,act,mem⟩ := ih (skip state yes hit) (by omega)
        have par : active j s := act
        refine ⟨j,par,?_⟩
        rw [loop,ite_eq_left (And.intro par score),yes]
        rcases List.mem_append.mp mem with here | later
        · exact List.mem_append_left _ here
        · exact List.mem_append_right _ (List.mem_append_right _ later)


abbrev Both := Bool → Table

def output : Report := fun xs _ _ => [code (selected xs)]

def second (r : Bool) (v : List Nat) (f : Bans) (tab : Both) (q : Nat) : Report :=
  fun xs score b =>
    walk (!r) v f (tab (!r)) q output (assign 0) ⟨b,⟨0,0⟩,xs,score,0,0⟩

def beginAt (r : Bool) : State :=
  ⟨initial r,initial (!r),[],0,5,2166136261⟩

def job (v : List Nat) (f : Bans) (tab : Both) (r : Bool) (j : Worker) :=
  walk r v f (tab r) 2991 (second r v f tab 5981) j (beginAt r)

theorem self_inside (t : Sites) : inside t t := fun _ _ _ => id

theorem empty_inside (t : Sites) : inside (fun _ => false) t := by simp [inside]

theorem both (len : v.length = 171) (small : Shards.bounded v 281)
    (ok : justified f) {tab : Both} (good : ∀ r, audited v r (tab r))
    (free : freeSet t) (high : 5981 ≤ mass v t)
    (big : 2991 ≤ mass v (meet t (axis r))) :
    ∃ j, code t ∈ job v f tab r j := by
  let a := meet t (axis r)
  let b := meet t (axis (!r))
  have firstReady : Live v r 2991 a b (beginAt r) := by
    refine ⟨start _,start _,?_,?_,?_,?_,?_,Or.inr (by change 0+(5-1)*281 < 2991; decide)⟩
    · simp [validPath,beginAt]
    · simp [inside,beginAt,selected]
    · intro i p l h
      exact (Bool.or_eq_true _ _).mpr (Or.inr (start_all r i p l (other t (axis r) i p l h)))
    · intro i p l h
      exact start_all (!r) i p l (other t (axis (!r)) i p l h)
    · have e : selected [] = (fun _ => false) := by funext i; simp [selected]
      simp only [beginAt,e,Shards.zero_mass,Nat.le_refl]
  have hand : goal v r 2991 a b (second r v f tab 5981) (code t) := by
    intro z ready same
    let w : State := ⟨z.b,⟨0,0⟩,z.xs,z.score,0,0⟩
    have next : Live v (!r) 5981 t (fun _ => false) w := by
      refine ⟨ready.back,?_,ready.path,?_,?_,empty_inside _,ready.paid,Or.inl rfl⟩
      · simp [proper,w,fits]
      · intro i p l h
        exact first t (axis r) i p l (ready.given i p l h)
      · intro i p l h
        apply (Bool.or_eq_true _ _).mpr
        exact (one_of_two r i).imp
          (fun on => same i p l ((Bool.and_eq_true _ _).mpr ⟨h,on⟩))
          (fun off => ready.reserve i p l ((Bool.and_eq_true _ _).mpr ⟨h,off⟩))
    have endGoal : goal v (!r) 5981 t (fun _ => false) output (code t) := by
      intro z zz comp
      exact List.mem_singleton.mpr (same_code comp zz.given)
    obtain ⟨j,act,hit⟩ := visit len small ok (good _) free (self_inside _) (empty_inside _)
      high endGoal next (Nat.le_refl _)
    have idj : assign 0 = j := act.resolve_left (fun bad => bad rfl)
    subst j
    exact hit
  obtain ⟨j,_,found⟩ := visit len small ok (good _) free (first t (axis r))
    (first t (axis (!r))) big hand firstReady (Nat.le_refl _)
  exact ⟨j,found⟩

def rows (f : Bans) (tab : Both) (r : Bool) :=
  (List.finRange 1024).flatMap (job Small.values f tab r)

def count (f : Bans) (tab : Both) := Traversal.total (rows f tab)

def checked (tab : Both) := ∀ r, audited Small.values r (tab r)

theorem contains {tab : Both} (ok : justified f) (cert : checked tab) {x : Nat}
    (e : eligible Small.values Small.cap x) (q : Direct.qualifies (index r) x = true) :
    ∃ j, x ∈ job Small.values f tab r j := by
  obtain ⟨clean,total,eq⟩ := Traversal.good_row e
  have bd : Shards.bounded Small.values 281 := by unfold Shards.bounded; decide +kernel
  obtain ⟨j,h⟩ := both (by decide +kernel) bd ok cert clean total ((Traversal.chosen _ _).mp q)
  exact ⟨j,eq ▸ h⟩

theorem lower {tab : Both} (ok : justified f) (cert : checked tab)
    {xs : List Nat} (distinct : family Small.values Small.cap xs) (r : Bool) :
    (xs.filter (Direct.qualifies (index r))).length ≤ (rows f tab r).length := by
  apply List.Nodup.length_le_of_subset (distinct.1.filter (Direct.qualifies (index r)))
  intro x hit
  obtain ⟨mem,q⟩ := List.mem_filter.mp hit
  obtain ⟨j,row⟩ := contains ok cert (distinct.2 x mem) q
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,row⟩

theorem lower_total {tab : Both} (ok : justified f) (cert : checked tab)
    {xs : List Nat} (distinct : family Small.values Small.cap xs) :
    (Direct.tally xs).1 + (Direct.tally xs).2 ≤ count f tab :=
  Nat.add_le_add (lower ok cert distinct false) (lower ok cert distinct true)

def tookOne (r : Bool) (s : Arms) (d : Nat) :=
  ((s.left ||| s.right).testBit d = true ∧ d < 43 ∧
    ∀ j, j < d → (s.left ||| s.right).testBit j = false) ∧
  0 < point r s d ∧ point r s d ≤ 171 ∧
  offered r s (point r s d) = true ∧ offered r (pop s d) (point r s d) = false ∧
  proper r (pop s d) ∧ weight (pop s d) < weight s ∧
  ∀ i, 0 < i → offered r s i = true → i ≠ point r s d → offered r (pop s d) i = true

theorem take_spec {r s d} (hs : proper r s) (yes : least s = some d) : tookOne r s d := by
  have h := first_bit yes
  obtain ⟨p,l,off⟩ := range_point hs yes
  have step := pop_step hs yes
  exact ⟨⟨by simpa only [Nat.testBit_or,Bool.or_eq_true] using h.1,h.2⟩,p,l,off,removed yes,
    step.1,step.2,fun _ pos a ne => preserve yes pos a ne⟩

theorem certification :
    (∀ r s d, proper r s → least s = some d → tookOne r s d) ∧
    (∀ f tab, justified f → checked tab →
      (∀ x r, eligible Small.values Small.cap x → Direct.qualifies (index r) x = true →
        ∃ j, x ∈ job Small.values f tab r j) ∧
      738 ≤ count f tab ∧
      (count f tab ≤ 738 → ∀ n : Nat, feasible n ↔ n < 171)) := by
  refine ⟨fun _ _ _ hs yes => take_spec hs yes,?_⟩
  intro f tab ok cert
  have bound := lower_total ok cert (Census.checked_family Small.inspect_ok)
  rw [Direct.stored] at bound
  refine ⟨fun _ _ e q => contains ok cert e q,bound,?_⟩
  intro normal
  have h : Direct.ceiling := fun _ good => Nat.le_trans (lower_total ok cert good) normal
  exact Small.by_count.2 (Direct.from_total h)


theorem empty_iff {r s} (hs : proper r s) :
    least s = none ↔ s.left ||| s.right = 0 := by
  simp only [least,List.find?_eq_none,List.mem_range]
  constructor
  · intro off
    apply Decidable.byContradiction
    intro nz
    obtain ⟨d,hit⟩ := Nat.exists_testBit_of_ne_zero nz
    have high := Nat.ge_two_pow_of_testBit hit
    have low := Nat.or_lt_two_pow hs.1.1 hs.1.2
    have lim : d < 43 := by
      apply Decidable.byContradiction
      intro big
      have p := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_gt big)
      omega
    exact off d lim hit
  · intro z d _
    rw [z,Nat.zero_testBit]
    decide

/-- Closed tables for the packed algorithm. A false coordinate at zero
is used when subtraction of two natural numbers would be negative. -/
def single (r : Bool) (i : Nat) : Arms :=
  if 0 < i ∧ i ≤ 171 ∧ axis r i = true then
    let j := (i-1)/2
    if j ≤ 42 then ⟨2^(42-j),0⟩ else ⟨0,2^(j-43)⟩
  else ⟨0,0⟩

theorem shown {r : Bool} {i k : Nat} (kp : 0 < k) (kl : k ≤ 171) :
    offered r (single r i) k = true ↔ axis r k = true ∧ k = i := by
  unfold offered present single
  simp only [axis,decide_eq_true_eq]
  repeat' first | omega | split
  all_goals simp only [Nat.testBit_two_pow,Nat.zero_testBit,Bool.and_eq_true,
    decide_eq_true_eq] <;> grind

def bans (r : Bool) (i j : Nat) : Arms :=
  if i=j then ⟨0,0⟩ else
    merge (merge (single r (2*i-j)) (single r (2*j-i)))
      (single r (if (i+j)%2=0 then (i+j)/2 else 0))

theorem ban_bit {r : Bool} {i j k : Nat} (kp : 0 < k) (kl : k ≤ 171) :
    offered r (bans r i j) k = true ↔
      axis r k = true ∧ i ≠ j ∧ (2*i=j+k ∨ 2*j=i+k ∨ 2*k=i+j) := by
  unfold bans
  split
  next eq => simp [eq,offered,present]
  next ne =>
    simp only [merge_bits,Bool.or_eq_true,shown kp kl]
    grind

theorem sound : justified bans := by
  intro r i j k ip il jp jl kp kl hit
  obtain ⟨_,ne,how⟩ := (ban_bit kp kl).mp hit
  unfold Traversal.veto
  simp only [decide_eq_true_eq]
  rcases how with first | middle | last
  · by_cases h : i<j
    · exact ⟨k,i-k,by omega,by omega,by omega,by omega⟩
    · exact ⟨j,i-j,by omega,by omega,by omega,by omega⟩
  · by_cases h : i<j
    · exact ⟨i,j-i,by omega,by omega,by omega,by omega⟩
    · exact ⟨k,j-k,by omega,by omega,by omega,by omega⟩
  · by_cases h : i<j
    · exact ⟨i,k-i,by omega,by omega,by omega,by omega⟩
    · exact ⟨j,k-j,by omega,by omega,by omega,by omega⟩


abbrev Hit (r : Bool) (b : Block) (m : Nat) (z : Nat × Nat) :=
  0 < z.1 ∧ 0 < z.2 ∧ z.1 + 2*z.2 ≤ 171 ∧
    cell r b m z.1 = true ∧ cell r b m (z.1+z.2) = true ∧ cell r b m (z.1+2*z.2) = true

/-- Use a suggested triple only after checking it. Absence of a valid
suggestion merely gives the score of the entire block. -/
def buildEntry (v : List Nat) (r : Bool) (b : Block) (plan : Nat → Nat × Nat)
    (m : Nat) : Nat :=
  let z := plan m
  if h : Hit r b m z then
    max (buildEntry v r b plan (erase m z.1))
      (max (buildEntry v r b plan (erase m (z.1+z.2)))
        (buildEntry v r b plan (erase m (z.1+2*z.2))))
  else mass v (cell r b m)
termination_by m
decreasing_by
  · exact erase_lt h.2.2.2.1
  · exact erase_lt h.2.2.2.2.1
  · exact erase_lt h.2.2.2.2.2

theorem build_ok (v : List Nat) (r : Bool) (suggest : Block → Nat → Nat × Nat) :
    audited v r (fun b => buildEntry v r b (suggest b)) := by
  intro b m _
  let z := suggest b m
  let T := buildEntry v r b (suggest b)
  let x := erase m z.1
  let y := erase m (z.1+z.2)
  let w := erase m (z.1+2*z.2)
  by_cases ok : Hit r b m z
  · have eq : T m = max (T x) (max (T y) (T w)) := by
      unfold T
      rw [buildEntry]
      exact dite_eq_left ok
    obtain ⟨hp,hd,last,l,c,e⟩ := ok
    right
    refine ⟨z.1,z.2,hp,hd,last,⟨l,?_⟩,⟨c,?_⟩,⟨e,?_⟩⟩
    · change T x ≤ T m
      rw [eq]
      exact Nat.le_max_left _ _
    · change T y ≤ T m
      rw [eq]
      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    · change T w ≤ T m
      rw [eq]
      exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  · left
    change mass v (cell r b m) ≤ buildEntry v r b (suggest b) m
    dsimp only [z] at ok
    rw [buildEntry]
    simp only [ok,↓reduceDIte, Nat.le_refl]

def triples (r : Bool) (b : Block) : List (Nat × Nat) :=
  ((List.range 171).flatMap fun i =>
    (List.range 85).map fun d => (i+1,d+1)).filter fun z =>
      decide (Hit r b (2^width b - 1) z)

def earliest (r : Bool) (b : Block) (m : Nat) :=
  ((triples r b).find? fun z => decide (Hit r b m z)).getD (0,0)

def tables (v : List Nat) : Both :=
  fun r b => buildEntry v r b (earliest r b)

theorem table_ok (v : List Nat) (r : Bool) : audited v r (tables v r) :=
  build_ok v r (earliest r)

def rowCount := count bans (tables Small.values)

/-- Only the upper bound on emitted rows is left to an external
calculation for these fully specified tables and this traversal. -/
theorem closed :
    (∀ r s, proper r s → (least s = none ↔ s.left ||| s.right = 0)) ∧
    justified bans ∧ checked (tables Small.values) ∧
    (∀ x r, eligible Small.values Small.cap x → Direct.qualifies (index r) x = true →
      ∃ j, x ∈ job Small.values bans (tables Small.values) r j) ∧
    738 ≤ rowCount ∧ (rowCount ≤ 738 → ∀ n : Nat, feasible n ↔ n < 171) :=
  ⟨fun _ _ h => empty_iff h,sound,table_ok _,certification.2 _ _ sound (table_ok _)⟩


/-- The ten lists of possible triples are shared by the small regression. -/
structure Supply where
  middle : List (Nat × Nat)
  left1 : List (Nat × Nat)
  left2 : List (Nat × Nat)
  right1 : List (Nat × Nat)
  right2 : List (Nat × Nat)

abbrev Plan := Bool → Block → List (Nat × Nat)

def phase (f : Plan) (r : Bool) : Supply :=
  ⟨f r .mid,f r .leftNear,f r .leftFar,
    f r .rightNear,f r .rightFar⟩

def byParity := (phase triples false,phase triples true)

def access (store : Supply × Supply) (r : Bool) (b : Block) : List (Nat × Nat) :=
  let data := if r then store.2 else store.1
  match b with
  | .mid => data.middle
  | .leftNear => data.left1
  | .leftFar => data.left2
  | .rightNear => data.right1
  | .rightFar => data.right2

theorem unpack (f : Plan) : access (phase f false,phase f true) = f := by
  funext r b
  cases r <;> cases b <;> rfl

def quicker (v : List Nat) : Both :=
  fun r b => buildEntry v r b (fun m =>
    ((access byParity r b).find? fun z => decide (Hit r b m z)).getD (0,0))

theorem same_table (v : List Nat) : quicker v = tables v := by
  have eq : access byParity = triples := unpack triples
  unfold quicker
  rw [eq]
  rfl


def seed (r : Bool) (xs : List Nat) : Arms :=
  xs.foldl (fun s i => merge s (single r i)) ⟨0,0⟩

def practiceSites : List Nat := [1,2,3,7,9,16,18,19,21,28,30]

def sample (r : Bool) (j : Worker) :=
  let v := List.replicate 171 1
  let s : State := ⟨seed r practiceSites,seed (!r) practiceSites,[],0,5,2166136261⟩
  walk r v bans (quicker v r) 5 (second r v bans (quicker v) 9) j s


/- This example is checked separately from the coverage theorem. -/
#guard sample false 397 ==
  [672563524,672530758,672530757,672563525,672432453,538345797,135692613]
#guard sample true 79 == []

end MathProof.W53.Machine
