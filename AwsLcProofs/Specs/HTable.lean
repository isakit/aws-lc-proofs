import AwsLcProofs.Specs.GHASH
import AwsLcProofs.Simd

/-!
The tables of powers of the hash key that the implementations of GHASH in AWS-LC
compute once for a key and use for every block.
-/

namespace AwsLc.GHASH

/-- The products of the hash key `H` that the table holds, `H^1` to `H^8`,
each the product of two earlier ones in the association that
`gcm_init_v8` computes. -/
def powers (H : BitVec 128) : List (BitVec 128) :=
  let p1 := H
  let p2 := mul p1 p1
  let p3 := mul p2 p1
  let p4 := mul p2 p2
  let p5 := mul p3 p2
  let p6 := mul p3 p3
  let p7 := mul p5 p2
  let p8 := mul p6 p2
  [p1, p2, p3, p4, p5, p6, p7, p8]

/-- The twelve quadwords of the table for the hash key `H`. Each power is
stored twisted with its doublewords swapped, and every third quadword holds
the sums of the doublewords of the twisted powers on either side, the
operands of the middle product of Karatsuba multiplication. -/
def htable (H : BitVec 128) : List (BitVec 128) :=
  match (powers H).map twist with
  | [t1, t2, t3, t4, t5, t6, t7, t8] =>
    [swap t1, kar t2 ++ kar t1, swap t2,
     swap t3, kar t4 ++ kar t3, swap t4,
     swap t5, kar t6 ++ kar t5, swap t6,
     swap t7, kar t8 ++ kar t7, swap t8]
  | _ => []

/-- The six quadwords of the table of `gcm_init_clmul` for the hash key `H`.
Each of the first four powers is stored twisted, and every third quadword holds
the sums of the doublewords of the two twisted powers before it. -/
def clmulTable (H : BitVec 128) : List (BitVec 128) :=
  match (powers H).map twist with
  | t1 :: t2 :: t3 :: t4 :: _ =>
    [t1, t2, kar t2 ++ kar t1, t3, t4, kar t4 ++ kar t3]
  | _ => []

end AwsLc.GHASH
