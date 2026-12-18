import AwsLcProofs.Bits

/-!
The multiplication of GHASH from NIST SP 800-38D, GHASH of a list of blocks,
and the representation of the hash key that the AArch64 implementations of
AWS-LC use.

A block is a bitvector whose most significant bit is the first bit of the
block in the bit string of SP 800-38D, so that the bytes of a block in memory
are its bytes from the most significant.
-/

namespace AwsLc.GHASH

/-- The reduction constant R of SP 800-38D, 11100001 followed by 120 zeros. -/
def R : BitVec 128 := 0xe1#128 <<< 120

/-- The value V of Algorithm 1 of SP 800-38D after one more iteration. -/
def vstep (v : BitVec 128) : BitVec 128 :=
  if v.getLsbD 0 then (v >>> 1) ^^^ R else v >>> 1

/-- Iteration `i` of Algorithm 1 of SP 800-38D on the values Z and V. -/
def mulStep (X : BitVec 128) (zv : BitVec 128 × BitVec 128) (i : Nat) :
    BitVec 128 × BitVec 128 :=
  (if X.getLsbD (127 - i) then zv.1 ^^^ zv.2 else zv.1, vstep zv.2)

/-- The product of `X` and `Y` in GF(2^128), by Algorithm 1 of SP 800-38D. -/
def mul (X Y : BitVec 128) : BitVec 128 :=
  ((List.range 128).foldl (mulStep X) (0#128, Y)).1

/-- Adds `b` shifted left by `i` when bit `i` of `a` is set. -/
def clmulStep (a b : BitVec 64) (acc : BitVec 128) (i : Nat) : BitVec 128 :=
  if a.getLsbD i then acc ^^^ (b.setWidth 128 <<< i) else acc

/-- The carry-less product of two doublewords. -/
def clmul (a b : BitVec 64) : BitVec 128 :=
  (List.range 64).foldl (clmulStep a b) 0#128

/-- The hash key `H` multiplied by x modulo the bit-reflected polynomial of
GHASH, which `gcm_init_v8` stores with its doublewords swapped as the first
element of the table. -/
def twist (H : BitVec 128) : BitVec 128 :=
  (H <<< 1) ^^^ (if H.getLsbD 127 then 0xc2000000000000000000000000000001#128
    else 0#128)

/-- GHASH of SP 800-38D from the value `X` in place of zero, which adds each
block to the value and multiplies the sum by the hash key `H`. -/
def ghash (H X : BitVec 128) (blocks : List (BitVec 128)) : BitVec 128 :=
  blocks.foldl (fun x b => mul (x ^^^ b) H) X

/-! The values of test case 2 of the GCM specification, where `H` is the
encryption of the zero block under the zero key, the ciphertext is one block,
and the second block of GHASH is the lengths. -/

example : mul 0x0388dace60b6a392f328c2b971b2fe78#128
    0x66e94bd4ef8a2c3b884cfa59ca342b2e#128 =
    0x5e2ec746917062882c85b0685353deb7#128 := by decide +kernel

example : mul (0x5e2ec746917062882c85b0685353deb7#128 ^^^ 0x80#128)
    0x66e94bd4ef8a2c3b884cfa59ca342b2e#128 =
    0xf38cbb1ad69223dcc3457ae5b6b0f885#128 := by decide +kernel

example : ghash 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128 0#128
    [0x0388dace60b6a392f328c2b971b2fe78#128, 0x80#128] =
    0xf38cbb1ad69223dcc3457ae5b6b0f885#128 := by decide +kernel

example : swap (twist 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128) =
    0x1099f4b39468565ccdd297a9df145877#128 := by decide +kernel

end AwsLc.GHASH
