import AwsLcProofs.GcmGmultV8.Exec
import AwsLcProofs.Specs.GHASHLinear

/-!
The value that `gcm_gmult_v8` computes is the product of GHASH. The value and
the product are linear in each argument, so they are equal when they agree on
every pair of unit vectors.
-/

namespace AwsLc.GcmGmultV8

open GHASH

/-- The value that `gcm_gmult_v8` stores for the block `X`, with the table of
`gcm_init_v8` for the hash key `H`, as a block. -/
def F (X H : BitVec 128) : BitVec 128 :=
  let t := twist H
  bswap (impl (bswap X) (swap t) (0#64 ++ (hi t ^^^ lo t)))

theorem twist_xor (a b : BitVec 128) : twist (a ^^^ b) = twist a ^^^ twist b := by
  simp only [twist]
  split <;> split <;> split <;> bv_decide

/-- Distributes exclusive or over the operations of `F` down to the operands of
`clmul`, unfolds the byte and doubleword permutations, and compares the sums
of the products. -/
macro "linear_tac" : tactic => `(tactic| (
  intro a b
  simp only [F, impl, bswap_xor, rev64_xor, swap_xor, lo_xor, hi_xor,
    twist_xor, lo_append, hi_append, clmul_xor_left, clmul_xor_right]
  simp only [bswap, swap, rev64, lo, hi, List.range, List.range.loop,
    List.foldl]
  bv_decide (config := { acNf := true, timeout := 300 })))

theorem F_linear_left (H : BitVec 128) : Linear (F · H) := by
  linear_tac

theorem F_linear_right (X : BitVec 128) : Linear (F X) := by
  linear_tac

/-- The value and the product agree on every pair of unit vectors, which the
compiled evaluator checks. -/
theorem F_unit : ∀ i < 128, ∀ j < 128, F (unit i) (unit j) = mul (unit i) (unit j) := by
  native_decide

theorem F_eq_mul (X H : BitVec 128) : F X H = mul X H :=
  bilinear_ext F_linear_left F_linear_right mul_linear_left mul_linear_right
    F_unit X H

end AwsLc.GcmGmultV8
