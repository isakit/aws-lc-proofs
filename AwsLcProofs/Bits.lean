import Std.Tactic.BVDecide

/-!
The doublewords and bytes of quadwords, and the permutations of them that the
AArch64 implementations use.
-/

namespace AwsLc

/-- The low doubleword of a quadword. -/
def lo (x : BitVec 128) : BitVec 64 := x.extractLsb' 0 64

/-- The high doubleword of a quadword. -/
def hi (x : BitVec 128) : BitVec 64 := x.extractLsb' 64 64

/-- The doublewords of a quadword in the other order. -/
def swap (x : BitVec 128) : BitVec 128 :=
  x.extractLsb' 0 64 ++ x.extractLsb' 64 64

/-- The bytes of a quadword in the other order. -/
def bswap (x : BitVec 128) : BitVec 128 :=
  (List.range 16).foldl
    (fun acc i => acc ||| (x.extractLsb' (8 * i) 8).setWidth 128 <<< (8 * (15 - i)))
    0#128

/-- The bytes of each doubleword in the other order. -/
def rev64 (x : BitVec 128) : BitVec 128 :=
  let r := fun (d : BitVec 64) =>
    d.extractLsb' 0 8 ++ d.extractLsb' 8 8 ++ d.extractLsb' 16 8 ++
    d.extractLsb' 24 8 ++ d.extractLsb' 32 8 ++ d.extractLsb' 40 8 ++
    d.extractLsb' 48 8 ++ d.extractLsb' 56 8
  r (hi x) ++ r (lo x)

theorem lo_append (a b : BitVec 64) : lo (a ++ b) = b := by
  simp only [lo]
  bv_decide

theorem hi_append (a b : BitVec 64) : hi (a ++ b) = a := by
  simp only [hi]
  bv_decide

theorem hi_append_lo (v : BitVec 128) : hi v ++ lo v = v := by
  simp only [hi, lo]
  bv_decide

theorem lo_xor (a b : BitVec 128) : lo (a ^^^ b) = lo a ^^^ lo b := by
  simp only [lo]
  bv_decide

theorem hi_xor (a b : BitVec 128) : hi (a ^^^ b) = hi a ^^^ hi b := by
  simp only [hi]
  bv_decide

theorem swap_xor (a b : BitVec 128) : swap (a ^^^ b) = swap a ^^^ swap b := by
  simp only [swap]
  bv_decide

theorem bswap_xor (a b : BitVec 128) : bswap (a ^^^ b) = bswap a ^^^ bswap b := by
  simp only [bswap, List.range, List.range.loop, List.foldl]
  bv_decide

theorem rev64_xor (a b : BitVec 128) : rev64 (a ^^^ b) = rev64 a ^^^ rev64 b := by
  simp only [rev64, hi, lo]
  bv_decide

theorem bswap_bswap (x : BitVec 128) : bswap (bswap x) = x := by
  simp only [bswap, List.range, List.range.loop, List.foldl]
  bv_decide

theorem swap_swap (x : BitVec 128) : swap (swap x) = x := by
  simp only [swap]
  bv_decide

theorem rev64_swap (x : BitVec 128) : rev64 (swap x) = bswap x := by
  simp only [rev64, swap, bswap, hi, lo, List.range, List.range.loop, List.foldl]
  bv_decide

theorem swap_rev64 (x : BitVec 128) : swap (rev64 x) = bswap x := by
  simp only [rev64, swap, bswap, hi, lo, List.range, List.range.loop, List.foldl]
  bv_decide

theorem rev64_eq (x : BitVec 128) : rev64 x = swap (bswap x) := by
  rw [← swap_rev64, swap_swap]

end AwsLc
