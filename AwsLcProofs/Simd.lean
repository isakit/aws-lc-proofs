import AwsLcProofs.Bits

/-!
The operations of Advanced SIMD instructions on quadwords, in which the
lemmas about the instructions of a model state their effects.
-/

namespace AwsLc

/-- Each doubleword shifted left by `k`. -/
def shl2d (k : Nat) (x : BitVec 128) : BitVec 128 :=
  (hi x <<< k) ++ (lo x <<< k)

/-- Each doubleword shifted right by `k` with zeros shifted in. -/
def ushr2d (k : Nat) (x : BitVec 128) : BitVec 128 :=
  (hi x >>> k) ++ (lo x >>> k)

/-- Word `i` of a quadword, from the least significant. -/
def word (x : BitVec 128) (i : Nat) : BitVec 32 := x.extractLsb' (32 * i) 32

/-- Each word shifted right by `k` with copies of its sign bit shifted in. -/
def sshr4s (k : Nat) (x : BitVec 128) : BitVec 128 :=
  (word x 3).sshiftRight k ++ (word x 2).sshiftRight k ++
    (word x 1).sshiftRight k ++ (word x 0).sshiftRight k

/-- Word `i` in every word. -/
def dup4s (i : Nat) (x : BitVec 128) : BitVec 128 :=
  word x i ++ word x i ++ word x i ++ word x i

/-- The byte `b` in every byte, which MOVI writes. The definition is
irreducible so that the execution of a program keeps it symbolic. -/
@[irreducible] def bytes16 (b : BitVec 8) : BitVec 128 := BitVec.replicate 16 b

/-- The sum of the doublewords of a quadword, the operand of the middle
product of Karatsuba multiplication. -/
def kar (x : BitVec 128) : BitVec 64 := hi x ^^^ lo x

theorem kar_xor (a b : BitVec 128) : kar (a ^^^ b) = kar a ^^^ kar b := by
  simp only [kar, hi, lo]
  bv_decide

/-- The low 128 bits of a vector register that an instruction of Advanced
SIMD writes. -/
theorem low128_append (v : BitVec 128) : (0#1920 ++ v).extractLsb' 0 128 = v := by
  bv_decide

/-- The carry of `a - b`, which is set when the subtraction does not borrow. -/
def subC (a b : BitVec 64) : Bool := BitVec.ule b a

/-- The signed overflow of `a - b`. -/
def subV (a b : BitVec 64) : Bool := (a.msb != b.msb) && ((a - b).msb != a.msb)

/-- The carry of `a + b`. -/
def addC (a b : BitVec 64) : Bool := BitVec.ult (a + b) a

/-- The signed overflow of `a + b`. -/
def addV (a b : BitVec 64) : Bool := (a.msb == b.msb) && ((a + b).msb != a.msb)

end AwsLc
