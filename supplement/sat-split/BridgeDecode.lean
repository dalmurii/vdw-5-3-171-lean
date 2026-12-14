import Bridge
import BridgeReverseSets

namespace W53Bridge
open MathProof.W53 Mask
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem next_mask (s : Sites) (hf : freeSet s) (hm : ¬ ∃ x ∈ Small.masks, representsMask s x)
    (hi : 5980 < mass Small.values s) :
    Census.atLeast Small.values 5980 729 := by
  have fam : Census.family Small.values 5980 Small.masks := Census.checked_family Small.inspect_ok
  have rep := Census.encode_spec s 171
  have notin : Census.encode s 171 ∉ Small.masks :=
    fun mem => hm ⟨_,mem,rep⟩
  refine ⟨Census.encode s 171 :: Small.masks, ⟨List.nodup_cons.mpr ⟨notin,fam.1⟩, ?_⟩, ?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨s,hf,hi,rep⟩
    · exact fam.2 x hx
  · rw [List.length_cons,Small.size]
    rfl

theorem high_of_top {n : Nat} (h : (BitVec.ofNat 16 (n+offset)).getLsbD 15 = true) :
    5980 < n := by
  apply Classical.byContradiction
  intro small
  have zero : (n+offset) / 2^15 = 0 := by unfold offset; omega
  rw [BitVec.getLsbD_ofNat, show 15 = 0 + 15 by rfl, Nat.testBit_add, zero] at h
  contradiction

def unpack (a : V → Bool) : Sites := fun j => a (.site (j-1))

theorem unpack_ok (a : V → Bool) : Agrees a (unpack a) := fun _ => rfl

theorem singleton_lit {a : V → Bool} {l : V × Bool} (h : ∃ q ∈ [l], a q.1 = q.2) :
    a l.1 = l.2 := by simpa using h

theorem end_sum {a : V → Bool} {w : List Nat} {s : Sites} (h : Holds a (scores w)) :
    ∀ b : Fin 16, a (.sum w.length b) = model w s (.sum w.length b) := by
  have last := (holds_append.mp (holds_append.mp h).1).2
  intro b
  have eq := singleton_lit (last _ (List.mem_map.mpr ⟨b,List.mem_finRange b,rfl⟩))
  simpa [model,rest,amount] using eq

theorem stage_mem {a : V → Bool} {w : List Nat} (h : Holds a (scores w))
    (i : Nat) (hi : i < w.length) : Holds a (stage i (w[i]?.getD 0)) :=
  fun c hc => (holds_append.mp (holds_append.mp h).1).1 c
    (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hc⟩)

end W53Bridge
