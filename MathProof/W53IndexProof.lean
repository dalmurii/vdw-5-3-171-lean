module
public import MathProof.W53Index
import all MathProof.W53Index
import all MathProof.W53Engine
import all MathProof.W53Compact
import all MathProof.W53Blocks
import all MathProof.W53Mask
import all MathProof.W53Search
import all MathProof.W53Projection
import all MathProof.W53Census
import all MathProof.W53

/-!
# Correctness of the two-byte dynamic programming tables

Every cell either receives its entire score, or is bounded by three
strictly earlier cells, one deletion per point of an actual progression.
The proof is uniform over the choice of suggested progressions.
-/

public section
namespace MathProof.W53.Engine
open Blocks Block Mask

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

theorem word_nat {n : Nat} (h : n < 2^64) : (word n).toNat = n :=
  Nat.mod_eq_of_lt h

theorem addr_nat {m : Nat} (h : m < 2^18) :
    ((word m + word m) &&& (524286 : W)).toNat = 2*m := by
  rw [UInt64.toNat_and, UInt64.toNat_add, word_nat (by omega : m < 2^64),
    Nat.mod_eq_of_lt (show m+m < 2^64 by omega)]
  rw [show m + m = m <<< 1 by simp [Nat.shiftLeft_eq, Nat.mul_two],
    show (524286 : W).toNat = (2^18-1 : Nat) <<< 1 by rfl, ← Nat.shiftLeft_and_distrib,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h, Nat.shiftLeft_eq, Nat.mul_comm]

theorem bytes_nat (x y : UInt8) :
    (x.toUInt64 + (y.toUInt64 <<< 8)).toNat = x.toNat + 256*y.toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.reduceToNat,
    UInt8.toNat_toUInt64, Nat.reduceMod, Nat.shiftLeft_eq, Nat.reducePow]
  have := x.toNat_lt
  have := y.toNat_lt
  omega

theorem load_eq (a : ByteArray) (m : Nat) (h : m < 2^18) (len : 2*m+1 < a.size) :
    load a m = a[2*m]!.toNat + 256 * a[2*m+1]!.toNat := by
  let i := (word m + word m) &&& (524286 : W)
  have e : i.toNat = 2*m := addr_nat h
  have j : (i+1).toNat = 2*m+1 := by
    rw [UInt64.toNat_add, e, show (1 : W).toNat = 1 by rfl, Nat.mod_eq_of_lt (by omega)]
  simp only [load, get2]
  rw [dite_eq_left (show (i+1).toNat < a.size by omega), bytes_nat]
  rw [← j, ← e, getElem!_pos a i.toNat (by omega), getElem!_pos a (i+1).toNat (by omega)]
  rfl

theorem write_here (a : ByteArray) (m s : Nat) (size : a.size = 2*m) (h : m < 2^18)
    (bound : s < 65536) : load (write a s) m = s := by
  rw [load_eq _ _ h (by simp only [write,ByteArray.size_push]; omega), ← size]
  rw [write, ByteArray.getElem!_push_lt (a.push s.toUInt8) _ a.size (by simp),
    ByteArray.getElem!_push_eq, ← ByteArray.size_push (bs := a) (b := s.toUInt8),
    ByteArray.getElem!_push_eq]
  change s % (2^8) + 256 * (s/256 % (2^8)) = s
  omega

theorem write_old (a : ByteArray) (m s : Nat) (len : 2*m+1 < a.size) (h : m < 2^18) :
    load (write a s) m = load a m := by
  have stay (i : Nat) (hi : i < a.size) : (write a s)[i]! = a[i]! := by
    rw [write, ByteArray.getElem!_push_lt (a.push s.toUInt8) _ i (by simp; omega),
      ByteArray.getElem!_push_lt _ _ i hi]
  rw [load_eq _ _ h (by simp only [write,ByteArray.size_push]; omega),
    load_eq _ _ h len, stay _ (by omega), stay _ len]

theorem get2_bound (a : ByteArray) (k : W) : (get2 a k).toNat < 65536 := by
  have cap (x y : UInt8) : (x.toUInt64 + (y.toUInt64 <<< 8)).toNat < 65536 := by
    rw [bytes_nat]
    have := x.toNat_lt
    have := y.toNat_lt
    omega
  simp only [get2]
  split
  · apply cap
  · decide +kernel

theorem amount_max (f : Nat → Bool) (v : List Nat) (j : Nat) : amount f j v ≤ v.sum := by
  induction v generalizing j with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [amount, List.sum_cons]
    exact Nat.add_le_add (by split <;> omega) (ih (j+1))

theorem mass_small (s : Sites) : mass Small.values s < 65536 :=
  Nat.lt_of_le_of_lt (amount_max _ _ _) (by decide +kernel)

theorem width_le (b : Block) : 2^width b ≤ (2:Nat)^18 := by
  cases b <;> decide +kernel

theorem fill_succ (r b f n) :
    fill r b f (n+1) = update r b (fill r b f n) n (f n) := by
  simp only [fill, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem length_fill (r b f n) : (fill r b f n).size = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [fill_succ,update,write,ByteArray.size_push,ByteArray.size_push,ih]
    omega

theorem previous (r b f n m) (h : m < n) (u : m < 2^18) :
    load (fill r b f n) m = load (fill r b f (m+1)) m := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with e|lt
    · rw [e]
    · rw [fill_succ,update,write_old _ _ _ (by rw [length_fill]; omega) u, ih lt]

def image (r : Bool) (b : Block) (f : Nat → Nat × Nat) :=
  load (fill r b f (2^width b))

theorem entry_eq (r b f m) (sm : m < 2^width b) :
    image r b f m =
      if Hit r b m (f m) then
        max (image r b f (erase m (f m).1))
          (max (image r b f (erase m ((f m).1+(f m).2)))
               (image r b f (erase m ((f m).1+2*(f m).2))))
      else mass Small.values (cell r b m) := by
  have upper := Nat.lt_of_lt_of_le sm (width_le b)
  have old (i : Nat) (h : cell r b m i = true) :
      image r b f (erase m i) = load (fill r b f m) (erase m i) := by
    have lt := erase_lt h
    unfold image
    rw [previous r b f _ _ (Nat.lt_trans lt sm) (Nat.lt_trans lt upper),
        previous r b f m _ lt (Nat.lt_trans lt upper)]
  have here : image r b f m = load (update r b (fill r b f m) m (f m)) m := by
    rw [image, previous r b f _ _ sm upper, fill_succ]
  rw [here,update,write_here _ _ _ (length_fill ..) upper]
  · split
    next h => rw [old _ h.2.2.2.1, old _ h.2.2.2.2.1, old _ h.2.2.2.2.2]
    · rfl
  · split
    · exact Nat.max_lt.mpr ⟨get2_bound .., Nat.max_lt.mpr ⟨get2_bound ..,get2_bound ..⟩⟩
    · exact mass_small _

def entries (t : Bank) : Table
  | .mid => load t.mid
  | .leftNear => load t.ln
  | .leftFar => load t.lf
  | .rightNear => load t.rn
  | .rightFar => load t.rf

theorem audit (r : Bool) : audited Small.values r (entries (bank r)) := by
  intro b m sm
  let f := hint (patterns r b)
  have agree : entries (bank r) b = image r b f := by
    cases b <;> simp only [entries,bank,packed,image,f]
  rw [agree]
  have key := entry_eq r b f m sm
  by_cases hit : Hit r b m (f m)
  · rw [ite_eq_left hit] at key
    obtain ⟨h,k,t,a,d,c⟩ := hit
    right
    refine ⟨(f m).1,(f m).2,h,k,t,⟨a,?_⟩,⟨d,?_⟩,⟨c,?_⟩⟩
    all_goals omega
  · rw [ite_eq_right hit] at key
    exact Or.inl (Nat.le_of_eq key.symm)

theorem low5 (p q s t u : W) (hp : p.toNat < 65536) (hq : q.toNat < 65536)
    (hs : s.toNat < 65536) (ht : t.toNat < 65536) (hu : u.toNat < 65536) :
    (p+q+s+t+u).toNat = p.toNat+q.toNat+s.toNat+t.toNat+u.toNat := by
  simp only [UInt64.toNat_add]
  omega

def arms (l r : W) : Arms := ⟨l.toNat,r.toNat⟩

theorem use_load (t : ByteArray) (i : W) :
    (get2 t i).toNat = load t i.toNat := by
  simp [load,word]

theorem estimate_exact (t : Bank) (l r : W) :
    estimate t l r = upper (arms l r) (entries t) := by
  unfold estimate bound
  rw [low5 _ _ _ _ _ (get2_bound ..) (get2_bound ..) (get2_bound ..) (get2_bound ..) (get2_bound ..)]
  simp only [use_load,upper,entries,lookup,arms,UInt64.toNat_shiftLeft,UInt64.toNat_shiftRight,
    UInt64.toNat_or, UInt64.toNat_and, UInt64.reduceToNat, Nat.reduceMod,Nat.reducePow, Nat.reduceSub]
  have le : r.toNat &&& 255 ≤ 255 := Nat.and_le_right
  rw [Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega : (r.toNat &&& 255) <<< 8 < 18446744073709551616)]

theorem estimate_bound (t : Bank) (l r : W) : estimate t l r < 327680 := by
  have key (b : Block) : entries t b (lookup (arms l r) b) < 65536 := by
    cases b <;> apply get2_bound
  rw [estimate_exact,upper]
  have := key mid
  have := key leftNear
  have := key leftFar
  have := key rightNear
  have := key rightFar
  omega

theorem rate_eq (r : Bool) (j : W) (h : j.toNat < 86) :
    atKey (bank r).rate j = Small.values[2*j.toNat + (ix r).toNat]?.getD 0 := by
  simp only [bank,prices,atKey, List.size_toArray, List.length_map, List.length_range,
    List.getElem_toArray, List.getElem_map, List.getElem_range]
  exact dite_eq_left h

end MathProof.W53.Engine
