import BridgeBase

/- A 16-bit suffix sum. Offset 26787 puts the cutoff at bit 15.
   Each full adder has local truth-table clauses, no solver assumptions. -/
namespace W53Bridge
open MathProof.W53 Mask
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

abbrev Word := BitVec 16
def offset : Nat := 26787

def rest (w : List Nat) (s : Sites) (i : Nat) : Word :=
  BitVec.ofNat 16 (amount (fun j => s (j+1)) i (w.drop i) + offset)

def piece (v : Nat) (x : Bool) : Word :=
  BitVec.ofNat 16 (if x then v else 0)

def model (w : List Nat) (s : Sites) : V → Bool
  | .site i => s (i+1)
  | .sum i b => (rest w s i).getLsbD b.val
  | .car i b => BitVec.carry b.val (piece (w[i]?.getD 0) (s (i+1))) (rest w s (i+1)) false

theorem rest_eq (w : List Nat) (s : Sites) {i : Nat} (hi : i < w.length) :
    rest w s i = piece (w[i]?.getD 0) (s (i+1)) + rest w s (i+1) := by
  simp only [rest, piece, List.getElem?_eq_getElem hi, Option.getD_some,
    List.drop_eq_getElem_cons hi, amount, Nat.add_assoc, BitVec.ofNat_add]

def gate (i v : Nat) (b : Fin 16) (x y z : Bool) : Rows :=
  let t := (piece v x).getLsbD b.val
  let guards : Clause := [(.site i, !x), (.sum (i+1) b, !y), (.car i b.castSucc, !z)]
  [guards ++ [(.sum i b, t ^^ (y ^^ z))],
   guards ++ [(.car i b.succ, t.atLeastTwo y z)]]

private theorem guarded (a : V → Bool) (p q r u : V) (x y z t : Bool)
    (h : a p = x → a q = y → a r = z → a u = t) :
    ∃ l ∈ [(p,!x), (q,!y), (r,!z), (u,t)], a l.1 = l.2 := by
  simp [or_and_right, exists_or]
  have either (m n : Bool) : m = !n ∨ m = n := by cases m <;> cases n <;> decide
  exact (either (a p) x).imp_right fun hp =>
    (either (a q) y).imp_right fun hq =>
      (either (a r) z).imp_right (h hp hq)

theorem gate_ok (w : List Nat) (s : Sites) {i : Nat} (hi : i < w.length)
    (b : Fin 16) (x y z : Bool) :
    Holds (model w s) (gate i (w[i]?.getD 0) b x y z) := by
  simp only [Holds, gate, List.cons_append, List.nil_append]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · apply guarded
    rintro rfl rfl rfl
    simp only [model, rest_eq w s hi, BitVec.getLsbD_add b.isLt, Fin.val_castSucc]
  · obtain rfl := List.mem_singleton.mp hc
    apply guarded
    rintro rfl rfl rfl
    simp only [model, Fin.val_succ, Fin.val_castSucc, BitVec.carry_succ]

def stage (i w : Nat) : Rows :=
  [(.car i 0,false)] :: (List.finRange 16).flatMap fun b =>
    [false,true].flatMap fun x => [false,true].flatMap fun y =>
      [false,true].flatMap fun z => gate i w b x y z

theorem flat_ok {α : Type} {a : V → Bool} {xs : List α} {g : α → Rows}
    (h : ∀ u ∈ xs, Holds a (g u)) : Holds a (xs.flatMap g) := by
  intro c hc
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp hc
  exact h u hu c mem

theorem stage_ok (w : List Nat) (s : Sites) {i : Nat} (hi : i < w.length) :
    Holds (model w s) (stage i (w[i]?.getD 0)) := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact ⟨_,List.mem_singleton_self _,by simp [model]⟩
  · exact (flat_ok (fun b _ => flat_ok (fun x _ => flat_ok (fun y _ =>
      flat_ok (fun z _ => gate_ok w s hi b x y z))))) c hc

theorem amount_bound (f : Nat → Bool) (i : Nat) (w : List Nat) :
    amount f i w ≤ w.sum := by
  induction w generalizing i with
  | nil => simp [amount]
  | cons v vs ih =>
    simp only [amount,List.sum_cons]
    specialize ih (i+1)
    split <;> omega

def scores (w : List Nat) : Rows :=
  ((List.range w.length).flatMap fun i => stage i (w[i]?.getD 0)) ++
  ((List.finRange 16).map fun b => [(.sum w.length b, (BitVec.ofNat 16 offset).getLsbD b.val)]) ++
  [[(.sum 0 15,true)]]

theorem top_bit {n : Nat} (h : 5980 < n) (u : n ≤ 30000) :
    (BitVec.ofNat 16 (n+offset)).getLsbD 15 = true := by
  have one : (n+offset) / 2^15 = 1 := by unfold offset; omega
  rw [BitVec.getLsbD_ofNat, show 15 = 0 + 15 by rfl, Nat.testBit_add, one]
  decide

theorem scores_ok (s : Sites) (h : 5980 < mass Small.values s) :
    Holds (model Small.values s) (scores Small.values) := by
  have ww : Small.values.sum = 30000 := by decide +kernel
  have bd : mass Small.values s ≤ 30000 := ww ▸ amount_bound (fun j => s (j+1)) 0 Small.values
  unfold scores
  rw [holds_append,holds_append]
  refine ⟨⟨flat_ok fun i hi => stage_ok _ _ (List.mem_range.mp hi), ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hc
    exact ⟨_,List.mem_singleton_self _,by simp [model,rest,amount]⟩
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    exact ⟨_,List.mem_singleton_self _,by
      change (rest Small.values s 0).getLsbD 15 = true
      simpa only [rest,List.drop_zero,mass] using top_bit h bd⟩

end W53Bridge
