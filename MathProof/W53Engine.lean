module

/-!
# Executable check of the 171-site list

For each qualifying target, choose a parity reaching 2991 and keep
one orientation of that parity. A worker is chosen on the fifth pick.
Both choices of every available site are searched before exclusion.
The two arms of each axis have bit zero at the central cut.
Every high-scoring leaf of the second pass checks both orientations.
All shifts are on 64-bit words, so the bounds in the coverage argument
are important. A pivot outside the permitted range fails the test.
-/

public section
namespace MathProof.W53.Engine

set_option Elab.async false
set_option maxHeartbeats 1000000

abbrev W := UInt64

@[inline] def word (n : Nat) : W := n.toUInt64
@[inline] def flag (d : W) : W := 1 <<< d
@[inline] def splitMask (r : Bool) : W := if r then 4398046511103 else 8796093022207
@[inline] def ix (r : Bool) : W := if r then 1 else 0
@[inline] def small (k : W) : Bool := k < 43

structure Bank where
  rate : Array Nat
  mid : ByteArray
  ln : ByteArray
  lf : ByteArray
  rn : ByteArray
  rf : ByteArray

structure Run where
  axis : Bool
  first : Bank
  last : Bank
  book : List Nat
  parts : W
  job : W

@[inline] def atKey (a : @& Array Nat) (k : W) : Nat :=
  if h : k.toNat < a.size then a[k.toNat] else 0

private theorem addr (k : W) :
    ((k+k) &&& (524286 : W)).toNat < (((k+k) &&& (524286 : W)) + 1).toNat := by
  simp only [UInt64.toNat_add, UInt64.toNat_and, UInt64.reduceToNat]
  have h : (k.toNat + k.toNat) % 2^64 &&& 524286 ≤ 524286 := Nat.and_le_right
  rw [Nat.mod_eq_of_lt (by omega : ((k.toNat + k.toNat) % 2^64 &&& 524286) + 1 < 2^64)]
  omega

@[inline] def get2 (a : @& ByteArray) (k : W) : W :=
  let i : W := (k+k) &&& 524286
  let j := i + 1
  if h : j.toNat < a.size then
    (a.get i.toNat (Nat.lt_trans (addr k) h)).toUInt64 + ((a.get j.toNat h).toUInt64 <<< 8)
  else 0

@[inline] def bound (t : @& Bank) (l r : W) : W :=
  get2 t.mid ((l &&& (255 : W)) ||| ((r &&& (255 : W)) <<< 8)) +
  get2 t.ln ((l >>> 8) &&& (131071 : W)) + get2 t.lf (l >>> 25) +
  get2 t.rn ((r >>> 8) &&& (131071 : W)) + get2 t.rf (r >>> 25)

@[inline] def estimate (t : @& Bank) (l r : W) : Nat := (bound t l r).toNat

def bits : Array Nat := #[0,1,48,2,57,49,28,3,61,58,50,42,38,29,17,4,
  62,55,59,36,53,51,43,22,45,39,33,30,24,18,12,5,63,47,56,27,60,41,37,16,
  54,35,52,21,44,32,23,11,46,26,40,15,34,20,31,10,25,14,19,9,13,8,7,6]

@[inline] def next (x : W) : W :=
  word (atKey bits (((x &&& (0-x)) * 0x03f79d71b4cb0a89) >>> 58))

/-- Exclude 2p-q on the same arm, where p has distance d
and q is on this arm (reversed) or on the other arm. -/
@[inline] def nearBan (d rev other : W) : W :=
  let i := d+d
  if i ≤ 42 then (rev >>> (42-i)) ||| (other <<< (i+1))
  else rev <<< (i-42)

@[inline] def farBan (d dbl : W) := dbl <<< d

@[inline] def oddBit (d : W) : W :=
  if d < 32 then flag (d+d+1) else 0

/-- The odd bit positions contain offsets 1 through 43.
Offsets 45 through 85 are stored at even positions 0 through 40. -/
@[inline] def source (u : W) : W := u &&& 0xaaaaaaaaaaaaaaaa

@[inline] def packedBit (d : W) : W :=
  if d < 22 then flag (d+d+1) else flag (d+d-44)

/-- The midpoint lies in the first parity, with both endpoints
on the same arm of the second parity. -/
@[inline] def inward (shift : Bool) (d u : W) : W :=
  let z := if shift then d+2 else d
  (source u >>> z) ||| ((u &&& (0x5555555555555555 : W)) <<< (45-z))

/-- Initial cross-arm bans due to a first-parity midpoint. -/
@[inline] def crossStart (opposite : Bool) (dbl other : W) :=
  if opposite then (dbl <<< 1) ||| (other &&& 1) else dbl >>> 1

@[inline] def across (u : W) : W :=
  let a : W := ((u >>> 1) &&& (0x5555555555555555 : W)) ||| ((u &&& (0x5555555555555555 : W)) <<< 1)
  let b : W := ((a >>> 2) &&& (0x3333333333333333 : W)) ||| ((a &&& (0x3333333333333333 : W)) <<< 2)
  let c : W := ((b >>> 4) &&& (0x0f0f0f0f0f0f0f0f : W)) ||| ((b &&& (0x0f0f0f0f0f0f0f0f : W)) <<< 4)
  let d : W := ((c >>> 8) &&& (0x00ff00ff00ff00ff : W)) ||| ((c &&& (0x00ff00ff00ff00ff : W)) <<< 8)
  let e : W := ((d >>> 16) &&& (0x0000ffff0000ffff : W)) ||| ((d &&& (0x0000ffff0000ffff : W)) <<< 16)
  ((e >>> 32) ||| (e <<< 32)) >>> 21

def chosen (l r : W) (j : Nat) : Bool :=
  if j ≤ 42 then l.toNat.testBit (42-j) else r.toNat.testBit (j-43)

def reading (axis : Bool) (a b x y : W) (i : Nat) : Bool :=
  if i%2 == (ix axis).toNat then chosen a b (i/2) else chosen x y (i/2)

def pack (s : Nat → Bool) : Nat → Nat
  | 0 => 0
  | i+1 => pack s i ||| (if s i then 2^i else 0)

@[noinline] def listed (ctx : @& Run) (a b x y : W) : Bool :=
  let s := reading ctx.axis a b x y
  ctx.book.contains (pack s 171) && ctx.book.contains (pack (fun i => s (170-i)) 171)

/-- Search the remaining parity after fixing the first one. -/
def tail (ctx : @& Run) (a b g h : W) : Nat → W → W → W → W → W → W → W → W → W → Bool
  | 0, l, r, x, y, _, _, _, _, s =>
    (l ||| r == 0) && (s < 5981 || listed ctx a b x y)
  | n+1, l, r, x, y, c, e, u, v, s =>
    if l ||| r == 0 then s < 5981 || listed ctx a b x y
    else if s + bound ctx.last l r < 5981 then true
    else
      let d := next (l ||| r)
      let m := flag d
      if !small d then false
      else if r &&& m != 0 then
        let t := r ^^^ m
        tail ctx a b g h n (l &&& ~~~(farBan d u)) (t &&& ~~~(nearBan d e x ||| inward (!ctx.axis) d h))
          x (y ||| m) c (e ||| flag (42-d)) u (v ||| oddBit d)
          (s + word (atKey ctx.last.rate (43+d))) &&
        tail ctx a b g h n l t x y c e u v s
      else if l &&& m != 0 then
        let t := l ^^^ m
        tail ctx a b g h n (t &&& ~~~(nearBan d c y ||| inward ctx.axis d g)) (r &&& ~~~(farBan d v))
          (x ||| m) y (c ||| flag (42-d)) e (u ||| oddBit d) v
          (s + word (atKey ctx.last.rate (42-d))) &&
        tail ctx a b g h n t r x y c e u v s
      else false

@[inline] def endFirst (ctx : @& Run) (a b u v lo hi : W) (score : Nat) : Bool :=
  if score < 2991 || (a >>> ix ctx.axis) < b then true
  else
    let l := across (~~~lo &&& 8796093022207)
    let r := ~~~hi &&& splitMask (!ctx.axis)
    tail ctx a b u v 86 l r 0 0 0 0 (crossStart (!ctx.axis) (source u) b)
      (crossStart ctx.axis (source v) a) (word score)

@[inline] def mixing (a b : W) :=
  let c := a * 0x9e3779b97f4a7c15 + b * 0xbf58476d1ce4e5b9
  let d := (c ^^^ (c >>> 30)) * 0x94d049bb133111eb
  d ^^^ (d >>> 31)

@[inline] def accepts (ctx : @& Run) (k a b : W) :=
  k != 4 || (mixing a b &&& (ctx.parts-1)) == ctx.job

/-- Visit first-axis subsets in order of distance from the central cut.
The row for job h is selected once, at inclusion of the fifth point. -/
def front (ctx : @& Run) :
    Nat → W → W → W → W → W → W → W → W → W → W → W → W → W → Nat → Bool
  | 0, l, r, a, b, _, _, u, v, _, _, lo, hi, _, s =>
    (l ||| r == 0) && endFirst ctx a b u v lo hi s
  | n+1, l, r, a, b, c, e, u, v, ev, od, lo, hi, k, s =>
    if l ||| r == 0 then endFirst ctx a b u v lo hi s
    else if s + estimate ctx.first l r < 2991 then true
    else
      let d := next (l ||| r)
      let m := flag d
      if !small d then false
      else
        let side := r &&& m != 0
        let j := if side then 43+d else 42-d
        let i := j >>> 1
        let p := i + ix ctx.axis
        let t := flag i
        let left := j &&& 1 == 0
        let f := if left then od else ev
        let ev' := if left then ev ||| t else ev
        let od' := if left then od else od ||| t
        let lo' := lo ||| (f <<< p)
        let hi' := hi ||| (f >>> (43-p))
        let s' := s + atKey ctx.first.rate j
        if side then
          let h := r ^^^ m
          (!accepts ctx k a (b ||| m) ||
            front ctx n (l &&& ~~~(farBan d (source u))) (h &&& ~~~(nearBan d e a))
              a (b ||| m) c (e ||| flag (42-d)) u (v ||| packedBit d)
              ev' od' lo' hi' (k+1) s') &&
          front ctx n l h a b c e u v ev od lo hi k s
        else if l &&& m != 0 then
          let h := l ^^^ m
          (!accepts ctx k (a ||| m) b ||
            front ctx n (h &&& ~~~(nearBan d c b)) (r &&& ~~~(farBan d (source v)))
              (a ||| m) b (c ||| flag (42-d)) e (u ||| packedBit d) v
              ev' od' lo' hi' (k+1) s') &&
          front ctx n h r a b c e u v ev od lo hi k s
        else false

def run (ctx : Run) : Bool :=
  front ctx 86 8796093022207 (splitMask ctx.axis) 0 0 0 0 0 0 0 0 0 0 0 0

end MathProof.W53.Engine
