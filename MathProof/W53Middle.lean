module
public import MathProof.W53Positions
import all MathProof.W53Positions
public import MathProof.W53Bits
import all MathProof.W53Bits
public import MathProof.W53IndexProof
import all MathProof.W53IndexProof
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
# Arithmetic of the two midpoint filters
-/

public section
namespace MathProof.W53.Engine
open Blocks Mask
open Search (axis)

set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1250000

variable {s : Sites} {p side : Bool} {a u d : W}

theorem packed_parity : ∀ i : Fin 64,
    ((0xaaaaaaaaaaaaaaaa : W).toNat.testBit i = decide (i.val%2 = 1)) ∧
    ((0x5555555555555555 : W).toNat.testBit i = decide (i.val%2 = 0)) := by
  decide +kernel

theorem Packed.low {j : Nat} (f : Packed s p side u) (lit : Lit (source u) j) :
    ∃ x < 43, At s p side x ∧ j = 2*x+1 := by
  obtain ⟨hu,hm⟩ := lit_and.mp lit
  obtain ⟨x,hx,h,eq⟩ := f j hu
  have odd : j%2 = 1 := of_decide_eq_true
    ((packed_parity ⟨j,lit64 hu⟩).1.symm.trans hm)
  exact ⟨x,hx,h,by omega⟩

theorem Packed.high {j : Nat} (f : Packed s p side u)
    (lit : Lit (u &&& (0x5555555555555555:W)) j) :
    ∃ x < 43, At s p side x ∧ j+45 = 2*x+1 := by
  obtain ⟨hu,hm⟩ := lit_and.mp lit
  obtain ⟨x,hx,h,eq⟩ := f j hu
  have even : j%2 = 0 := of_decide_eq_true
    ((packed_parity ⟨j,lit64 hu⟩).2.symm.trans hm)
  exact ⟨x,hx,h,by omega⟩

theorem Packed.avoid {i : Nat} (f : Packed s p side u) (free : freeSet s)
    (hd : d.toNat < 43) (hi : i < 43) (atD : At s (!p) side d.toNat)
    (atI : At s (!p) side i) : ¬ Lit (inward (nearer p side) d u) i := by
  let z := if nearer p side then d+2 else d
  have ht : z.toNat = d.toNat+(if nearer p side then 2 else 0) := by
    unfold z; split
    · exact add_nat (by simp only [UInt64.reduceToNat]; omega)
    · rfl
  have hz : z.toNat < 45 := by rw [ht]; split <;> omega
  intro bad
  rcases lit_or.mp bad with low|high
  · obtain ⟨x,hx,mem,eq⟩ := f.low ((lit_right (by omega : z.toNat < 64)).mp low)
    exact diagonal free atI atD mem hi hd hx (by omega)
  · have eq : (45-z).toNat = 45-z.toNat := sub_nat (by change z.toNat ≤ 45; omega)
    obtain ⟨j,hj,t⟩ := shift_source (by omega : (45-z).toNat < 64) high
    obtain ⟨x,hx,mem,e⟩ := f.high hj
    exact diagonal free atI atD mem hi hd hx (by omega)

theorem far_odd {i j : Nat} (hi : i < 43) (eq : i = 2*j+1)
    (atJ : At s p side j) :
    ∃ m, Goal s m ∧ site p (!side) 0 + site p side i = 2*m := by
  refine ⟨_,atJ,?_⟩
  cases side <;> simp [site,locate,slotNo] <;> omega

theorem Packed.far (f : Packed s p side u) : Far s p side (source u) := by
  intro i hi h
  obtain ⟨j,_,mem,eq⟩ := f.low h
  exact far_odd hi eq mem

theorem Far.grow (prev : Far s p side u) (hd : d.toNat < 43) (mem : At s p side d.toNat) :
    Far s p side (u ||| oddBit d) := by
  intro i hi h
  rw [lit_or] at h
  rcases h with old|now
  · exact prev i hi old
  simp only [oddBit,UInt64.lt_iff_toNat_lt,UInt64.reduceToNat] at now
  split at now
  · have eq : (d+d).toNat = d.toNat+d.toNat := add_nat (by omega)
    have e : (d+d+1).toNat = d.toNat+d.toNat+1 :=
      (add_nat (by simp only [eq,UInt64.reduceToNat]; omega)).trans (by rw [eq]; rfl)
    have := (lit_flag (by omega : (d+d+1).toNat < 64)).mp now
    exact far_odd hi (j := d.toNat) (by omega) mem
  · exact False.elim (lit_zero i now)

theorem Packed.cross (f : Packed s p side u) (opp : Support s p (!side) a) :
    Far s (!p) side (crossStart (!(nearer p side)) (source u) a) := by
  intro i hi h
  unfold crossStart at h
  split at h
  · rcases lit_or.mp h with low|at0
    · obtain ⟨k,hk,m⟩ := shift_source (by decide : (1:W).toNat < 64) low
      obtain ⟨j,hj,mem,eq⟩ := f.low hk
      refine ⟨_,mem,?_⟩
      rename_i e
      cases side <;> cases p <;> simp [site,locate,slotNo,nearer,ix] at e m ⊢ <;> omega
    · obtain ⟨a0,he⟩ := lit_and.mp at0
      have iz : i = 0 := (lit_flag (by decide : (0:W).toNat < 64)).mp he
      refine ⟨_,(opp _ a0).2,?_⟩
      rename_i e
      cases side <;> cases p <;> simp [site,locate,slotNo,nearer,ix] at e ⊢ <;> omega
  · obtain ⟨j,hj,mem,eq⟩ := f.low ((lit_right (by decide : (1:W).toNat < 64)).mp h)
    refine ⟨_,mem,?_⟩
    rename_i e
    cases side <;> cases p <;> simp [site,locate,slotNo,nearer,ix] at e eq ⊢ <;> omega

theorem half_odd (j : W) : (j >>> 1).toNat = j.toNat/2 := by
  rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

theorem even_iff (j : W) : (j &&& 1 == 0) = true ↔ j.toNat%2 = 0 := by
  rw [beq_iff_eq, ← UInt64.toNat_inj,UInt64.toNat_and,
    show (1:W).toNat = 1 by rfl,show (0:W).toNat = 0 by rfl,Nat.and_one_is_mod]

def cell (side : Bool) (d : W) := if side then 43+d else 42-d

theorem cell_eq (side : Bool) (hd : d.toNat < 43) :
    (cell side d).toNat = slotNo side d.toNat := by
  unfold cell slotNo
  split
  · exact add_nat (by simp only [UInt64.reduceToNat]; omega)
  · exact sub_nat (by simp only [UInt64.reduceToNat]; omega)

def Alternating (s : Sites) (p : Bool) (ev od : W) : Prop :=
  (∀ i, Lit ev i → Goal s (locate p (2*i))) ∧
  (∀ i, Lit od i → Goal s (locate p (2*i+1)))

def Barred (s : Sites) (p : Bool) (lo hi : W) : Prop :=
  (∀ j, j < 43 → Lit lo j → ¬ Goal s (locate (!p) j)) ∧
  (∀ j, j < 43 → Lit hi j → ¬ Goal s (locate (!p) (43+j)))

variable {ev od j lo hi : W}

theorem Alternating.update (h : Alternating s p ev od)
    (hj : j.toNat < 86) (mem : Goal s (locate p j.toNat)) :
    Alternating s p
      (if j &&& 1 == 0 then ev ||| flag (j >>> 1) else ev)
      (if j &&& 1 == 0 then od else od ||| flag (j >>> 1)) := by
  have hhalf := half_odd j
  split
  · rename_i he
    have := (even_iff j).mp he
    refine ⟨?_,h.2⟩
    intro i hit
    rcases lit_or.mp hit with old|new
    · exact h.1 _ old
    · have eq := (lit_flag (by omega : (j >>> 1).toNat < 64)).mp new
      rw [show 2*i = j.toNat by omega]
      exact mem
  · rename_i he
    have := mt (even_iff j).mpr he
    refine ⟨h.1,?_⟩
    intro i hit
    rcases lit_or.mp hit with old|new
    · exact h.2 _ old
    · have eq := (lit_flag (by omega : (j >>> 1).toNat < 64)).mp new
      rw [show 2*i+1 = j.toNat by omega]
      exact mem

theorem Alternating.blocked (h : Alternating s p ev od) (free : freeSet s)
    (mem : Goal s (locate p j.toNat)) {i : Nat}
    (used : Lit (if j &&& 1 == 0 then od else ev) i) :
    ¬ Goal s (locate (!p) (i+j.toNat/2+(ix p).toNat)) := by
  intro bad
  split at used
  · rename_i he
    have := (even_iff j).mp he
    apply no_middle free mem bad (h.2 i used)
    all_goals cases p <;> simp [locate,ix] <;> omega
  · rename_i he
    have := mt (even_iff j).mpr he
    apply no_middle free mem bad (h.1 i used)
    all_goals cases p <;> simp [locate,ix] <;> omega

theorem Barred.update (b : Barred s p lo hi) (h : Alternating s p ev od) (free : freeSet s)
    (hj : j.toNat < 86) (mem : Goal s (locate p j.toNat)) :
    Barred s p
      (lo ||| ((if j &&& 1 == 0 then od else ev) <<< ((j >>> 1) + ix p)))
      (hi ||| ((if j &&& 1 == 0 then od else ev) >>> ((43:W)-((j >>> 1) + ix p)))) := by
  let z : W := (j >>> 1) + ix p
  have low := half_odd j
  have smallp := ix_small p
  have hz : z.toNat = j.toNat/2+(ix p).toNat := by
    unfold z
    rw [add_nat (by omega),low]
  have hi' : ((43:W)-z).toNat = 43-z.toNat := sub_nat (by simp only [UInt64.reduceToNat]; omega)
  constructor
  · intro k hk hit
    rcases lit_or.mp hit with old|new
    · exact b.1 _ hk old
    obtain ⟨i,active,eq⟩ := shift_source (by omega : z.toNat < 64) new
    rw [show k = i+j.toNat/2+(ix p).toNat by omega]
    exact h.blocked (j := j) (i := i) free mem active
  · intro k hk hit
    rcases lit_or.mp hit with old|new
    · exact b.2 _ hk old
    have active := (lit_right (by omega : ((43:W)-z).toNat < 64)).mp new
    rw [show 43+k = (((43:W)-z).toNat+k)+j.toNat/2+(ix p).toNat by omega]
    exact h.blocked (j := j) (i := ((43:W)-z).toNat+k) free mem active

end MathProof.W53.Engine
