import AwsLcProofs.Simd
import Isakit

/-!
The operations of SSE instructions on quadwords, in which the lemmas about the
instructions of a model state their effects, and the addresses of user memory
on x86-64.
-/

namespace AwsLc

/-- Each word all ones where the word of `x` is greater than the word of `y` as
signed integers, and zero elsewhere. -/
def gt4s (x y : BitVec 128) : BitVec 128 :=
  let w := fun i => if (word y i).slt (word x i) then 0xffffffff#32 else 0#32
  w 3 ++ w 2 ++ w 1 ++ w 0

/-- Byte `i` of the result of PSHUFB, which the byte `i` of `m` selects from
`x`, or zero when its top bit is set. -/
def shuffleByte (x m : BitVec 128) (i : Nat) : BitVec 8 :=
  if m.getLsbD (8 * i + 7) then 0#8
  else (x >>> (0#121 ++ m.extractLsb' (8 * i) 4 ++ 0#3)).extractLsb' 0 8

/-- The bytes of `x` that the bytes of `m` select. -/
def shuffle (x m : BitVec 128) : BitVec 128 :=
  let b := shuffleByte x m
  b 15 ++ b 14 ++ b 13 ++ b 12 ++ b 11 ++ b 10 ++ b 9 ++ b 8 ++
    b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0

theorem shuffle_reverse (x : BitVec 128) :
    shuffle x 0x000102030405060708090a0b0c0d0e0f#128 = bswap x := by
  simp only [shuffle, shuffleByte, bswap, List.range, List.range.loop, List.foldl]
  bv_decide

/-- The `n` bytes at `a` are below 2^47, where the addresses of user memory
end. -/
def User (a : BitVec 64) (n : Nat) : Prop := a.toNat + n ≤ 2 ^ 47

theorem User.canonical {a : BitVec 64} {n : Nat} (h : User a n) (k : BitVec 64)
    (hk : k.toNat < n) :
    (a + k).getLsbD 47 = false ∧ (a + k).extractLsb' 48 16 = 0#16 := by
  have h' : a + k < 0x800000000000#64 := by
    simp only [User] at h
    bv_omega
  constructor <;> bv_decide

theorem User.first {a : BitVec 64} {n : Nat} (h : User a n) (hn : 0 < n) :
    a.getLsbD 47 = false ∧ a.extractLsb' 48 16 = 0#16 := by
  simpa using h.canonical 0#64 hn

/-- A part of a range of user memory is user memory. -/
theorem User.part {a : BitVec 64} {n : Nat} (h : User a n) (k : BitVec 64)
    (i : Nat) (hi : k.toNat + i ≤ n) : User (a + k) i := by
  simp only [User] at h ⊢
  bv_omega

theorem User.prefix {a : BitVec 64} {n : Nat} (h : User a n) (i : Nat)
    (hi : i ≤ n) : User a i := by
  simp only [User] at h ⊢
  omega

/-- The sum over the bits of `a` that a loop computes by a conditional
exclusive or takes each term as zero when its bit is clear. -/
theorem ite_xor_self {c : Prop} [Decidable c] (a b : BitVec 128) :
    (if c then a ^^^ b else a) = a ^^^ (if c then b else 0#128) := by
  split <;> simp

theorem xor_ite_congr {c : Prop} [Decidable c] {x y a b : BitVec 128}
    (h : x = y) (h' : a = b) :
    (x ^^^ if c then a else 0#128) = (y ^^^ if c then b else 0#128) := by
  rw [h, h']

theorem ite_congr_then {c : Prop} [Decidable c] {a b : BitVec 128} (h : a = b) :
    (if c then a else 0#128) = (if c then b else 0#128) := by
  rw [h]

end AwsLc
