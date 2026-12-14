module
public import MathProof.W53Packing
import all MathProof.W53
import all MathProof.W53Packing

/-!
# Why the local enumeration rules suffice

An inductive relation specifies the permitted search trees.
The coverage theorem checks exclusion, score pruning, the two passes,
parity, and restoration of reflections. It does not assert that an
external program executed a complete traversal.
-/

public section
namespace MathProof.W53

/-- Reflection interchanges sites 1 and 171 and preserves site parity. -/
def flip (s : Sites) : Sites := fun a => if a ≤ 172 then s (172-a) else s a

theorem flip_twice (s : Sites) : flip (flip s) = s := by
  funext a
  by_cases h : a ≤ 172
  · simp only [flip, h, Nat.sub_le, ↓reduceIte, Nat.sub_sub_self h]
  · simp [flip, h]

theorem flip_free {s : Sites} (hs : freeSet s) : freeSet (flip s) := by
  intro a d ha hd last f g
  have m := hs (172-(a+2*d)) d (by omega) hd (by omega)
  rw [show 172-(a+2*d)+d = 172-(a+d) by omega,
      show 172-(a+2*d)+2*d = 172-a by omega] at m
  simp only [flip, ite_eq_left (show a ≤ 172 by omega), ite_eq_left (show a+d ≤ 172 by omega),
    ite_eq_left (show a+2*d ≤ 172 by omega)] at f g ⊢
  exact Bool.eq_false_iff.mpr fun h => Bool.eq_false_iff.mp (m h g) f

set_option maxHeartbeats 1000000 in
theorem weight_symmetric : ∀ i : Fin 171, weight (i.val+1) = weight (171-i.val) :=
  by decide +kernel

theorem flip_score (s : Sites) : score (flip s) = score s := by
  have inv (n : Nat) (hn : n ≤ 171) :
      subtotal (flip s) n + subtotal s (171-n) = score s := by
    induction n with
    | zero => exact Nat.zero_add (score s)
    | succ n ih =>
      specialize ih (by omega)
      have h : n < 171 := hn
      have equal : weight (n+1) = weight (171-n) := weight_symmetric ⟨n,h⟩
      have eq : subtotal s (171-n) = subtotal s (171-(n+1)) +
          (if s (171-n) then weight (171-n) else 0) := by
        have e : 171-(n+1)+1 = 171-n := by omega
        exact (congrArg (subtotal s) e.symm).trans (by
          rw [subtotal, e])
      rw [eq] at ih
      rw [subtotal, flip, ite_eq_left (show n+1 ≤ 172 by omega), equal]
      rw [show 172-(n+1) = 171-n by omega]
      omega
  have atEnd := inv 171 (by decide)
  have zero : subtotal s (171-171) = 0 := rfl
  rw [zero, Nat.add_zero] at atEnd
  exact atEnd

theorem flip_odd (s : Sites) : score (onOdd (flip s)) = score (onOdd s) := by
  rw [← flip_score (onOdd s)]
  apply congrArg score
  funext a
  by_cases h : a ≤ 172
  · have e : (172-a)%2 = a%2 := by omega
    simp [flip, onOdd, h, e]
  · simp [flip, onOdd, h]

theorem flip_even (s : Sites) : score (onEven (flip s)) = score (onEven s) := by
  have b (t : Sites) : score t = score (onOdd t) + score (onEven t) := split_mass t 171
  have g := b (flip s)
  rw [flip_score, flip_odd] at g
  exact Nat.add_left_cancel (g.symm.trans (b s))

def projection (s : Sites) (start : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => projection s start k + if s (start+2*k) then 2^k else 0

def oddMask (s : Sites) := projection s 1 86
def evenMask (s : Sites) := projection s 2 85

def restored (l : List Item) (s : Sites) : Prop :=
  (∃ x ∈ l, represents s x) ∧ ∃ y ∈ l, represents (flip s) y

theorem flip_rep {s : Sites} {l : List Item} (h : restored l (flip s)) :
    ∃ x ∈ l, represents s x := by
  have := h.2
  rw [flip_twice] at this
  exact this

def primaryOrientation (s : Sites) : Prop :=
  (16946 ≤ score (onOdd s) ∧ oddMask s ≤ oddMask (flip s)) ∨
  (score (onOdd s) < 16946 ∧ 17055 ≤ score (onEven s) ∧ evenMask s ≤ evenMask (flip s))

def secondaryOrientation (s : Sites) : Prop :=
  (17000 ≤ score (onOdd s) ∧ oddMask (flip s) ≤ oddMask s) ∨
  (17001 ≤ score (onEven s) ∧ evenMask (flip s) ≤ evenMask s)

def rawCover (canon : Sites → Prop) (l : List Item) : Prop :=
  ∀ s, freeSet s → 34000 ≤ score s → canon s → restored l s

theorem orientation_enough {canon : Sites → Prop} {l : List Item}
    (both : ∀ s, 34000 ≤ score s → canon s ∨ canon (flip s))
    (h : rawCover canon l) : complete l := by
  intro s hs high
  rcases both s high with chosen | chosen
  · exact (h s hs high chosen).1
  · exact flip_rep (h (flip s) (flip_free hs) (by rw [flip_score]; exact high) chosen)

theorem primary_enough {l : List Item} (h : rawCover primaryOrientation l) : complete l := by
  apply orientation_enough _ h
  intro s high
  have := split_necessary s high
  simp only [primaryOrientation, flip_odd, flip_even, flip_twice]
  omega

theorem secondary_enough {l : List Item} (h : rawCover secondaryOrientation l) : complete l := by
  apply orientation_enough _ h
  intro s high
  have split : score s = score (onOdd s) + score (onEven s) := split_mass s 171
  simp only [secondaryOrientation, flip_odd, flip_even, flip_twice]
  omega

/-- Site indices are one-based, both parity and projection indices start at zero. -/
def site (r i : Nat) := 1+r+2*i

def byEndpoints (s : Sites) : Prop :=
  ∀ r i k : Nat, r ≤ 1 → i < k → site r k ≤ 171 →
    s (site r i) = true → s (site r k) = true → s (1+r+i+k) = false

theorem endpoints_iff (s : Sites) : freeSet s ↔ byEndpoints s := by
  constructor
  · intro h r i k _ hi last left right
    have a : 0 < site r i := by unfold site; omega
    have b : site r i + 2*(k-i) = site r k := by unfold site; omega
    have c : site r i + (k-i) = 1+r+i+k := by unfold site; omega
    apply Bool.eq_false_iff.mpr
    intro mid
    have gap := h (site r i) (k-i) a (by omega) (by omega) left (c.symm ▸ mid)
    rw [b, right] at gap
    contradiction
  · intro h a d ha hd last left mid
    let r := (a-1)%2
    let i := (a-1)/2
    have e : site r i = a := by unfold site r i; omega
    have e' : site r (i+d) = a+2*d := by unfold site r i; omega
    have cent : 1+r+i+(i+d) = a+d := by unfold r i; omega
    apply Bool.eq_false_iff.mpr
    intro right
    have gap := h r i (i+d) (by unfold r; omega) (by omega)
      (by omega) (e.symm ▸ left) (e'.symm ▸ right)
    rw [cent, mid] at gap
    contradiction

theorem same_axis_midpoint (r i k : Nat) (even : (i+k)%2 = 0) :
    1+r+i+k = site r ((i+k)/2) := by unfold site; omega

theorem mixed_midpoint (r i k : Nat) (hr : r ≤ 1) (odd : (i+k)%2 = 1) :
    1+r+i+k = site (1-r) ((i+k)/2 + r) := by unfold site; omega

theorem mixed_even_odd (r u v : Nat) (hr : r ≤ 1) :
    1+r+2*u+(2*v+1) = site (1-r) (u+v+r) := by unfold site; omega

theorem mixed_tail (r i j k : Nat) (hr : r ≤ 1) :
    site (1-r) j + site (1-r) k = 2 * site r i ↔ j+k+1 = 2*i+2*r := by
  unfold site
  omega

theorem low_window (r i j d : Nat) (hi : i ≤ 85) (hj : j ≤ 85) (hd : d ≤ 42) :
    j+(42-d)+1 = 2*i+2*r ↔ 2*(85-i) = 127-j+2*r+d := by omega

theorem high_window (r i j d : Nat) (hr : r ≤ 1) :
    j+(43+d)+1 = 2*i+2*r ↔ 2*i = 44+j-2*r+d := by omega

/-- Inclusion on the finite problem domain. -/
def inside (x y : Sites) : Prop :=
  ∀ i : Nat, 0 < i → i ≤ 171 → x i = true → y i = true

theorem inside_free {x y : Sites} (sub : inside x y) (hy : freeSet y) : freeSet x :=
  fun a d ha hd hend h₁ h₂ => Bool.eq_false_iff.mpr fun h₃ =>
    Bool.eq_false_iff.mp (hy a d ha hd hend (sub a ha (by omega) h₁)
      (sub (a+d) (by omega) (by omega) h₂)) (sub _ (by omega) hend h₃)

theorem score_le {x y : Sites} (sub : inside x y) : score x ≤ score y := by
  have aux (i : Nat) (h : i ≤ 171) : subtotal x i ≤ subtotal y i := by
    induction i with
    | zero => exact Nat.le_refl 0
    | succ i ih =>
      specialize ih (by omega)
      simp only [subtotal]
      have s := sub (i+1) (by omega) h
      grind
  exact aux 171 (by decide)

def capValid (f : Sites) (v : Nat) : Prop :=
  ∀ x, freeSet x → inside x f → score x ≤ v

def dropSite (f : Sites) (i : Nat) : Sites := fun a => f a && decide (a ≠ i)

theorem drop_keeps {x f : Sites} {i : Nat}
    (h : inside x f) (miss : x i ≠ true) : inside x (dropSite f i) :=
  fun a ha hi hit => Bool.and_eq_true _ _ |>.mpr
    ⟨h a ha hi hit, decide_eq_true (fun e => miss (e ▸ hit))⟩

theorem full_cap (f : Sites) : capValid f (score f) :=
  fun _ _ sub => score_le sub

/-- A valid upper bound follows by deleting each point of a single triple. -/
theorem deletion_cap (f : Sites) (a d A B C : Nat) (ha : 0 < a) (hd : 0 < d)
    (last : a+2*d ≤ 171) (first : capValid (dropSite f a) A)
    (middle : capValid (dropSite f (a+d)) B) (third : capValid (dropSite f (a+2*d)) C) :
    capValid f (max A (max B C)) := by
  intro x hx sub
  by_cases p : x a = true
  · by_cases q : x (a+d) = true
    · have h := third x hx (drop_keeps sub (Bool.eq_false_iff.mp (hx a d ha hd last p q)))
      omega
    · have h := middle x hx (drop_keeps sub q)
      omega
  · have h := first x hx (drop_keeps sub p)
    omega

def union (x y : Sites) : Sites := fun i => x i || y i
def meet (x y : Sites) : Sites := fun i => x i && y i

theorem combine_caps {f g : Sites} {F G : Nat} (hf : capValid f F) (hg : capValid g G) :
    capValid (union f g) (F+G) := by
  intro s hs sub
  have a : inside (meet s f) s ∧ inside (meet s f) f := by
    simp only [inside, meet]
    grind
  have b : inside (meet s g) s ∧ inside (meet s g) g := by
    simp only [inside, meet]
    grind
  have lim (i : Nat) (h : i ≤ 171) :
      subtotal s i ≤ subtotal (meet s f) i + subtotal (meet s g) i := by
    induction i with
    | zero => exact Nat.le_refl 0
    | succ i ih =>
      specialize ih (by omega)
      have either := sub (i+1) (by omega) h
      simp only [subtotal]
      have ef : meet s f (i+1) = (s (i+1) && f (i+1)) := rfl
      have eg : meet s g (i+1) = (s (i+1) && g (i+1)) := rfl
      unfold union at either
      grind
  exact Nat.le_trans (lim 171 (by decide)) (Nat.add_le_add
    (hf _ (inside_free a.1 hs) a.2) (hg _ (inside_free b.1 hs) b.2))

def put (s : Sites) (j : Nat) : Sites := fun a => s a || decide (a=j)

theorem put_inside {s x : Sites} (sub : inside s x) {j : Nat} (hit : x j = true) :
    inside (put s j) x := by
  simp only [inside, put] at *
  grind

/-- Local rules for the search. A cut needs only a valid cap. A deleted
proposal must be incompatible with the points already chosen. -/
inductive Traversed (cut : Nat) (result : Sites → Prop) : Sites → Sites → Prop where
  | prune (s f : Sites) (u : Nat) (bound : capValid (union s f) u) (belowCut : u < cut) :
      Traversed cut result s f
  | leaf (s f : Sites) (finished : inside f s)
      (record : ∀ x, inside s x → inside x s → result x) : Traversed cut result s f
  | exclude (s f g : Sites)
      (why : ∀ j, 0 < j → j ≤ 171 → f j = true → g j = false → ¬ freeSet (put s j))
      (next : Traversed cut result s g) : Traversed cut result s f
  | split (s f : Sites) (j : Nat)
      (take : Traversed cut result (put s j) (dropSite f j))
      (skip : Traversed cut result s (dropSite f j)) : Traversed cut result s f

theorem Traversed.covers {cut : Nat} {result : Sites → Prop} {s f x : Sites}
    (tree : Traversed cut result s f) (safe : freeSet x) (high : cut ≤ score x)
    (sub : inside s x) (allowed : inside x (union s f)) : result x := by
  induction tree with
  | prune s f u bound low =>
    exact False.elim (Nat.not_lt_of_ge (Nat.le_trans high (bound x safe allowed)) low)
  | leaf s f fin record =>
    apply record _ sub
    simp only [inside, union] at *
    grind
  | exclude s f g why _ ih =>
    apply ih sub
    intro j hj hj' hit
    rcases (Bool.or_eq_true _ _).mp (allowed j hj hj' hit) with old | avail
    · exact (Bool.or_eq_true _ _).mpr (Or.inl old)
    · have legal := inside_free (put_inside sub hit) safe
      have keep : g j = true := by
        cases h : g j
        · exact False.elim (why j hj hj' avail h legal)
        · rfl
      exact (Bool.or_eq_true _ _).mpr (Or.inr keep)
  | split s f j _ _ yes no =>
    by_cases hit : x j = true
    · apply yes (put_inside sub hit)
      simp only [inside, union, put, dropSite] at *
      grind
    · apply no sub
      simp only [inside, union, dropSite] at *
      grind

def odds : Sites := fun a => decide (a%2=1)
def compl (a : Sites) : Sites := fun i => !(a i)

/-- Start with one parity. A correctly oriented first projection must be
followed by a traversal of the remaining positions. -/
def twoPasses (axis : Sites) (cut : Nat) (required : Sites → Prop) (l : List Item) : Prop :=
  Traversed cut (fun x =>
    (∃ t, required t ∧ meet t axis = x) →
      Traversed 34000 (fun t => required t → restored l t) x (compl axis))
    (fun _ => false) axis

theorem twoPasses.covers {l : List Item} {cut : Nat} {req : Sites → Prop} {axis s : Sites}
    (h : twoPasses axis cut req l) (hs : freeSet s) (high : 34000 ≤ score s)
    (proj : cut ≤ score (meet s axis)) (must : req s) : restored l s := by
  unfold twoPasses at h
  have incl : inside (meet s axis) s := by simp only [inside, meet]; grind
  have done := h.covers (inside_free incl hs) proj (by simp [inside]) (by
    simp only [inside, union, meet]
    grind)
  exact (done ⟨s, must, rfl⟩).covers hs high incl (by
    simp only [inside, union, meet, compl]
    grind) must

def primaryRun (l : List Item) : Prop :=
  twoPasses odds 16946 (fun s => 16946 ≤ score (onOdd s) ∧ oddMask s ≤ oddMask (flip s)) l ∧
  twoPasses (compl odds) 17055 (fun s => score (onOdd s) < 16946 ∧
    17055 ≤ score (onEven s) ∧ evenMask s ≤ evenMask (flip s)) l

def secondaryRun (l : List Item) : Prop :=
  twoPasses odds 17000 (fun s => 17000 ≤ score (onOdd s) ∧ oddMask (flip s) ≤ oddMask s) l ∧
  twoPasses (compl odds) 17001 (fun s =>
    17001 ≤ score (onEven s) ∧ evenMask (flip s) ≤ evenMask s) l

theorem primary_complete {l : List Item} (t : primaryRun l) : complete l :=
  primary_enough fun _ hs high chosen => chosen.elim
    (fun h => t.1.covers hs high h.1 h)
    (fun h => t.2.covers hs high h.2.1 h)

theorem secondary_complete {l : List Item} (t : secondaryRun l) : complete l :=
  secondary_enough fun _ hs high chosen => chosen.elim
    (fun h => t.1.covers hs high h.1 h)
    (fun h => t.2.covers hs high h.1 h)

theorem either_complete (l : List Item) (h : primaryRun l ∨ secondaryRun l) : complete l :=
  h.elim primary_complete secondary_complete

end MathProof.W53
