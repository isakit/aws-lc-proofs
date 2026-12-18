import Std.Tactic.BVDecide

/-!
A flat, byte-addressed memory with little-endian accesses, which the
environments of the models use for `Mem`.
-/

namespace AwsLc

/-- Memory as a function from 64-bit addresses to bytes. -/
abbrev Memory := BitVec 64 → BitVec 8

namespace Memory

/-- The little-endian doubleword at `a`. -/
def read64 (m : Memory) (a : BitVec 64) : BitVec 64 :=
  m (a + 7) ++ m (a + 6) ++ m (a + 5) ++ m (a + 4) ++
  m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-- The little-endian quadword at `a`. -/
def read128 (m : Memory) (a : BitVec 64) : BitVec 128 :=
  m.read64 (a + 8) ++ m.read64 a

/-- The memory with the little-endian doubleword `v` at `a`. -/
def write64 (m : Memory) (a : BitVec 64) (v : BitVec 64) : Memory :=
  fun x => if x - a < 8 then v.extractLsb' (8 * (x - a).toNat) 8 else m x

theorem write64_apply_of_le {m : Memory} {a x : BitVec 64} {v : BitVec 64}
    (h : 8 ≤ x - a) : m.write64 a v x = m x := by
  simp only [write64]
  rw [if_neg (by bv_omega)]

theorem add_sub_add (a c d : BitVec 64) : a + c - (a + d) = c - d := by
  bv_decide

theorem add_sub_self (a c : BitVec 64) : a + c - a = c := by
  bv_decide

theorem self_sub_add (a d : BitVec 64) : a - (a + d) = 0#64 - d := by
  bv_decide

theorem read128_write64_write64 (m : Memory) (a x y : BitVec 64) :
    ((m.write64 a x).write64 (a + 8#64) y).read128 a = y ++ x := by
  simp only [Memory.read128, Memory.read64, Memory.write64, BitVec.add_assoc,
    BitVec.reduceAdd, add_sub_add, add_sub_self, self_sub_add, BitVec.sub_self,
    BitVec.reduceSub, BitVec.reduceLT, BitVec.toNat_ofNat, reduceIte]
  bv_decide

theorem write64_write64_frame (m : Memory) (a x y b : BitVec 64)
    (h : 16#64 ≤ b - a) : ((m.write64 a x).write64 (a + 8#64) y) b = m b := by
  simp only [Memory.write64]
  rw [if_neg (by bv_omega), if_neg (by bv_omega)]

end Memory

end AwsLc
