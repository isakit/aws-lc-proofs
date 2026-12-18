import AwsLcProofs.GcmInitV8.Exec
import AwsLcProofs.Specs.GHASHLinear
import AwsLcProofs.Specs.HTable

/-!
The values that `gcm_init_v8` stores are the table of GHASH. Its first value
is the twisted hash key, and each product of two twisted powers is the
twisted product of the powers. A product and the twisted product are linear
in each power, so they are equal when they agree on every pair of unit
vectors.
-/

namespace AwsLc.GcmInitV8

open GHASH

theorem twistImpl_eq (H : BitVec 128) : twistImpl (swap H) = twist H := by
  simp only [twistImpl, twist, C0, swap, lo, hi, shl2d, ushr2d, sshr4s,
    dup4s, word]
  unfold bytes16
  split <;> bv_decide

theorem swap_swap (x : BitVec 128) : swap (swap x) = x := by
  simp only [swap]
  bv_decide

theorem lo_xor_swap (x : BitVec 128) : lo (x ^^^ swap x) = kar x := by
  simp only [lo, swap, kar, hi]
  bv_decide

theorem hi_xor_swap (x : BitVec 128) : hi (x ^^^ swap x) = kar x := by
  simp only [lo, swap, kar, hi]
  bv_decide

theorem lo_swap (x : BitVec 128) : lo (swap x) = hi x := by
  simp only [lo, swap, hi]
  bv_decide

theorem hi_swap (x : BitVec 128) : hi (swap x) = lo x := by
  simp only [lo, swap, hi]
  bv_decide

/-- The product of `core` for twisted operands `P` and `Q`, with the sums of
the doublewords in the order of the operands. -/
def prodSame (P Q : BitVec 128) : BitVec 128 :=
  core (swap (twist P)) (swap (twist Q)) (twist P ^^^ swap (twist P))
    (twist Q ^^^ swap (twist Q)) C0

/-- The product of `core` with the sums of the doublewords in the other
order. -/
def prodSwapped (P Q : BitVec 128) : BitVec 128 :=
  core (swap (twist P)) (swap (twist Q)) (twist Q ^^^ swap (twist Q))
    (twist P ^^^ swap (twist P)) C0

/-- Distributes exclusive or over the operations of a product down to the
operands of `clmul`, unfolds the doubleword permutations, and compares the
sums of the products. -/
macro "linear_tac" : tactic => `(tactic| (
  intro a b
  simp only [prodSame, prodSwapped, core, twist_xor, swap_xor, lo_xor, hi_xor,
    lo_swap, hi_swap, lo_append, hi_append, Isakit.clmul_xor_left,
    Isakit.clmul_xor_right]
  simp only [swap, lo, hi]
  bv_decide (config := { acNf := true, timeout := 300 })))

theorem prodSame_linear_left (Q : BitVec 128) : Linear (prodSame · Q) := by
  linear_tac

theorem prodSame_linear_right (P : BitVec 128) : Linear (prodSame P) := by
  linear_tac

theorem prodSwapped_linear_left (Q : BitVec 128) : Linear (prodSwapped · Q) := by
  linear_tac

theorem prodSwapped_linear_right (P : BitVec 128) : Linear (prodSwapped P) := by
  linear_tac

theorem twistMul_linear_left (Q : BitVec 128) :
    Linear (fun P => twist (mul Q P)) := by
  intro a b
  simp only [mul_linear_right Q a b, twist_xor]

theorem twistMul_linear_right (P : BitVec 128) :
    Linear (fun Q => twist (mul Q P)) := by
  intro a b
  simp only [mul_linear_left P a b, twist_xor]

/-- The products and the twisted product agree on every pair of unit
vectors, which the compiled evaluator checks. -/
theorem prodSame_unit : ∀ i < 128, ∀ j < 128,
    prodSame (unit i) (unit j) = twist (mul (unit j) (unit i)) := by
  native_decide

theorem prodSwapped_unit : ∀ i < 128, ∀ j < 128,
    prodSwapped (unit i) (unit j) = twist (mul (unit j) (unit i)) := by
  native_decide

theorem prodSame_eq (P Q : BitVec 128) : prodSame P Q = twist (mul Q P) :=
  bilinear_ext prodSame_linear_left prodSame_linear_right
    (fun Q => twistMul_linear_left Q) (fun P => twistMul_linear_right P)
    prodSame_unit P Q

theorem prodSwapped_eq (P Q : BitVec 128) :
    prodSwapped P Q = twist (mul Q P) :=
  bilinear_ext prodSwapped_linear_left prodSwapped_linear_right
    (fun Q => twistMul_linear_left Q) (fun P => twistMul_linear_right P)
    prodSwapped_unit P Q

theorem core_same (P Q : BitVec 128) :
    core (swap (twist P)) (swap (twist Q)) (twist P ^^^ swap (twist P))
      (twist Q ^^^ swap (twist Q)) C0 = twist (mul Q P) :=
  prodSame_eq P Q

theorem core_swapped (P Q : BitVec 128) :
    core (swap (twist P)) (swap (twist Q)) (twist Q ^^^ swap (twist Q))
      (twist P ^^^ swap (twist P)) C0 = twist (mul Q P) :=
  prodSwapped_eq P Q

/-- The values that `gcm_init_v8` stores for the hash key `H`, loaded with its
doublewords swapped, are the table of `H`. -/
theorem values_eq (H : BitVec 128) : values (swap H) = htable H := by
  simp only [values, twistImpl_eq, swap_swap, core_same, core_swapped,
    lo_xor_swap, hi_xor_swap, htable, powers, List.map]

end AwsLc.GcmInitV8
