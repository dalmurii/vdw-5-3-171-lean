module
public import MathProof.W53Traversal
import all MathProof.W53Search
import all MathProof.W53Traversal
import all MathProof.W53Projection
import all MathProof.W53Census
import all MathProof.W53Mask
import all MathProof.W53

/-!
# Verifying the direct search's packed score bound

Two 43-bit words index five tables. The certificate for one entry
consists of a bound on the whole cell, or just one progression and
three inequalities to earlier entries. No optimality is required.
This file proves the rule for any conforming tables. The C tables
for the specific weights are checked outside the kernel.
-/

public section
namespace MathProof.W53.Blocks
open Mask Search

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 2400000

inductive Block where
  | mid | leftNear | leftFar | rightNear | rightFar
  deriving DecidableEq
open Block

structure Arms where
  left : Nat
  right : Nat

def fits (s : Arms) := s.left < 2^43 ∧ s.right < 2^43

def width : Block → Nat
  | mid => 16
  | leftNear | rightNear => 17
  | leftFar | rightFar => 18

/-- Numeric indices in the order of the five C arrays in upper. -/
def lookup (s : Arms) : Block → Nat
  | mid => (s.left &&& (2^8-1)) ||| ((s.right &&& (2^8-1)) <<< 8)
  | leftNear => (s.left >>> 8) &&& (2^17-1)
  | leftFar => s.left >>> 25
  | rightNear => (s.right >>> 8) &&& (2^17-1)
  | rightFar => s.right >>> 25

/-- An index in a projection, in the range 0 through 85. -/
def present (s : Arms) (j : Nat) : Bool :=
  if j ≤ 42 then s.left.testBit (42-j) else s.right.testBit (j-43)

def block (j : Nat) : Block :=
  if j < 18 then leftFar
  else if j < 35 then leftNear
  else if j < 51 then mid
  else if j < 68 then rightNear
  else rightFar

def slot (j : Nat) : Nat :=
  if j < 18 then 17-j
  else if j < 35 then 34-j
  else if j ≤ 42 then 42-j
  else if j < 51 then j-35
  else if j < 68 then j-51
  else j-68

theorem slot_width {j : Nat} (hj : j < 86) : slot j < width (block j) := by
  unfold slot block
  grind [width]

/-- Projected coordinates carried by each entry of the C price array. -/
def coord (k : Nat) : Block → Nat
  | mid => if k < 8 then 42-k else k+35
  | leftNear => 34-k
  | leftFar => 17-k
  | rightNear => k+51
  | rightFar => k+68

theorem locate (j : Nat) : coord (slot j) (block j) = j := by
  unfold slot block
  grind [coord]

theorem location {j k : Nat} (b : block j = block k) (u : slot j = slot k) : j = k := by
  have e := locate j
  rw [b,u,locate] at e
  exact e.symm

theorem index_bound {s : Arms} (hs : fits s) (b : Block) :
    lookup s b < 2 ^ width b := by
  rcases hs with ⟨hl,hr⟩
  cases b with
  | mid =>
    apply Nat.or_lt_two_pow
    · have a := Nat.and_lt_two_pow s.left (show 2^8-1 < 2^8 by decide)
      change s.left &&& (2^8-1) < 2^16
      omega
    · have a := Nat.and_lt_two_pow s.right (show 2^8-1 < 2^8 by decide)
      change ((s.right &&& (2^8-1)) <<< 8) < 2^16
      rw [Nat.shiftLeft_eq]
      omega
  | leftNear | rightNear =>
    exact Nat.and_lt_two_pow _ (show 2^17-1 < 2^17 by decide)
  | leftFar | rightFar =>
    simp only [width, lookup,Nat.shiftRight_eq_div_pow]
    omega

theorem exact_bit (s : Arms) (j : Nat) :
    (lookup s (block j)).testBit (slot j) = present s j := by
  unfold slot block present
  repeat' first | omega | split
  all_goals
    simp only [lookup,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
      Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
    grind


/-- The short axis ends at site 170. A putative site 172 is ignored
in every comparison, including those for words with the padding bit. -/
def cell (r : Bool) (b : Block) (m : Nat) : Sites :=
  fun i => axis r i && decide (block ((i-1)/2) = b) && m.testBit (slot ((i-1)/2))

def erase (m i : Nat) := m ^^^ 2^(slot ((i-1)/2))

theorem erase_lt {r : Bool} {b : Block} {m i : Nat} (yes : cell r b m i = true) :
    erase m i < m := by
  have bit := (Bool.and_eq_true _ _).mp yes |>.2
  have le : erase m i &&& m = erase m i := by
    apply Nat.eq_of_testBit_eq
    intro j
    simp only [erase,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_two_pow]
    grind
  have ne : erase m i ≠ m := by
    intro eq
    have zero : (erase m i).testBit (slot ((i-1)/2)) = false := by
      simp [erase,bit]
    rw [eq,bit] at zero
    contradiction
  exact Nat.lt_of_le_of_ne (le ▸ (Nat.and_le_right : erase m i &&& m ≤ m)) ne

theorem retain {r : Bool} {b : Block} {m i : Nat} {t : Sites}
    (pos : 0 < i) (yes : cell r b m i = true) (no : t i ≠ true)
    (sub : inside t (cell r b m)) : inside t (cell r b (erase m i)) := by
  intro k kp kl mem
  have here := sub k kp kl mem
  simp only [cell,axis,Bool.and_eq_true,decide_eq_true_eq] at yes here ⊢
  have different : slot ((i-1)/2) ≠ slot ((k-1)/2) := by
    intro same
    have eq := location (yes.1.2.trans here.1.2.symm) same
    have ieq : i = k := by
      have := yes.1.1
      have := here.1.1
      omega
    exact no (ieq.symm ▸ mem)
  refine ⟨here.1,?_⟩
  simp [erase,Nat.testBit_two_pow_of_ne different,here.2]

abbrev Table := Block → Nat → Nat

def witness (r : Bool) (b : Block) (m : Nat) (a : Nat → Nat) (i : Nat) :=
  cell r b m i = true ∧ a (erase m i) ≤ a m

def audited (v : List Nat) (r : Bool) (tab : Table) : Prop :=
  ∀ b m, m < 2 ^ width b →
    mass v (cell r b m) ≤ tab b m ∨
      ∃ i d : Nat, 0 < i ∧ 0 < d ∧ i+2*d ≤ 171 ∧
        witness r b m (tab b) i ∧ witness r b m (tab b) (i+d) ∧
        witness r b m (tab b) (i+2*d)

theorem one_bound {v : List Nat} (len : v.length = 171) {r tab} (ok : audited v r tab)
    {t : Sites} (free : freeSet t) (b : Block) (m : Nat) (small : m < 2 ^ width b)
    (sub : inside t (cell r b m)) : mass v t ≤ tab b m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases ok b m small with exactScore | ⟨i,d,pos,step,lim,a,c,e⟩
    · exact Nat.le_trans (mono len sub) exactScore
    have dropPoint (j : Nat) (jp : 0 < j) (test : witness r b m (tab b) j) (no : t j ≠ true) :
        mass v t ≤ tab b m := by
      have lt := erase_lt test.1
      exact Nat.le_trans (ih _ lt (Nat.lt_trans lt small) (retain jp test.1 no sub)) test.2
    by_cases left : t i = true
    · by_cases middle : t (i+d) = true
      · exact dropPoint _ (by omega) e (Bool.eq_false_iff.mp (free i d pos step lim left middle))
      · exact dropPoint _ (by omega) c middle
    · exact dropPoint _ pos a left


def offered (r : Bool) (s : Arms) : Sites :=
  fun i => axis r i && present s ((i-1)/2)

theorem unpacked (r : Bool) (s : Arms) (i : Nat) :
    offered r s i = cell r (block ((i-1)/2)) (lookup s (block ((i-1)/2))) i := by
  simp [offered,cell,exact_bit]

def upper (s : Arms) (tab : Table) :=
  tab mid (lookup s mid) + tab leftNear (lookup s leftNear) +
  tab leftFar (lookup s leftFar) + tab rightNear (lookup s rightNear) +
  tab rightFar (lookup s rightFar)

def joined (f : Block → Sites) : Sites :=
  union (union (union (union (f mid) (f leftNear)) (f leftFar)) (f rightNear)) (f rightFar)

theorem joined_bound {v : List Nat} (len : v.length = 171) {f : Block → Sites} {g : Block → Nat}
    (part : ∀ b u, freeSet u → inside u (f b) → mass v u ≤ g b)
    {t : Sites} (h : freeSet t) (incl : inside t (joined f)) :
    mass v t ≤ g mid + g leftNear + g leftFar + g rightNear + g rightFar := by
  have step {w z : Sites} {n : Nat} (b : Block)
      (left : ∀ y, freeSet y → inside y z → mass v y ≤ n)
      (hw : freeSet w) (sub : inside w (union z (f b))) :
      mass v w ≤ n + g b := by
    exact Nat.le_trans (split_cost len sub) (Nat.add_le_add
      (left _ (inside_free (first _ _) hw) (other _ _))
      (part b _ (inside_free (first _ _) hw) (other _ _)))
  exact step rightFar (fun _ => step rightNear (fun _ => step leftFar (fun _ =>
    step leftNear (part mid)))) h incl

theorem safe {v : List Nat} (len : v.length = 171) {r tab} (ok : audited v r tab)
    {s : Arms} (hs : fits s) {a t : Sites}
    (free : freeSet t) (live : inside t (union a (offered r s))) :
    mass v t ≤ mass v a + upper s tab := by
  let f := fun b => cell r b (lookup s b)
  let g := fun b => tab b (lookup s b)
  have part (b : Block) (u : Sites) (fu : freeSet u) (inb : inside u (f b)) :
      mass v u ≤ g b := one_bound len ok fu _ _ (index_bound hs b) inb
  have all : inside t (union a (joined f)) := by
    intro i pos lim hit
    rcases (Bool.or_eq_true _ _).mp (live i pos lim hit) with aa | here
    · exact (Bool.or_eq_true _ _).mpr (Or.inl aa)
    apply (Bool.or_eq_true _ _).mpr
    right
    rw [unpacked] at here
    change f (block ((i-1)/2)) i = true at here
    cases e : block ((i-1)/2) <;> rw [e] at here <;> simp [joined,union,here]
  exact Nat.le_trans (split_cost len all) (Nat.add_le_add (mono len (other t a))
    (joined_bound len part (inside_free (first _ _) free) (other _ _)))

theorem certification :
    (∀ s, fits s → ∀ b, lookup s b < 2 ^ width b) ∧
    (∀ j, j < 86 → slot j < width (block j)) ∧
    (∀ s j, (lookup s (block j)).testBit (slot j) = present s j) ∧
    (∀ v : List Nat, v.length = 171 → ∀ r tab, audited v r tab → ∀ s, fits s →
      ∀ a t, freeSet t → inside t (union a (offered r s)) →
        mass v t ≤ mass v a + upper s tab) :=
  ⟨fun _ h b => index_bound h b, fun _ h => slot_width h, exact_bit,
    fun _ len _ _ ok _ hs _ _ free live => safe len ok hs free live⟩

end MathProof.W53.Blocks
