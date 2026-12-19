import AwsLcProofs.GcmGmultClmul.Exec
import AwsLcProofs.Specs.GHASHLinear

/-!
The value that `gcm_gmult_clmul` computes is the product of GHASH. The value and
the product are linear in each argument, so they are equal when they agree on
every pair of unit vectors.
-/

namespace AwsLc.GcmGmultClmul

open GHASH

/-- The product that `gcm_gmult_clmul` computes for the block `X`, with the
table of `gcm_init_clmul` for the hash key `H`. -/
def F (X H : BitVec 128) : BitVec 128 := core X (twist H) (kar (twist H))

theorem shl2d_xor (k : Nat) (a b : BitVec 128) :
    shl2d k (a ^^^ b) = shl2d k a ^^^ shl2d k b := by
  simp only [shl2d, hi_xor, lo_xor, BitVec.shiftLeft_xor_distrib]
  bv_decide

theorem ushr2d_xor (k : Nat) (a b : BitVec 128) :
    ushr2d k (a ^^^ b) = ushr2d k a ^^^ ushr2d k b := by
  simp only [ushr2d, hi_xor, lo_xor, BitVec.ushiftRight_xor_distrib]
  bv_decide

theorem shl_xor (a b : BitVec 128) : (a ^^^ b) <<< 64 = a <<< 64 ^^^ b <<< 64 :=
  BitVec.shiftLeft_xor_distrib a b 64

theorem shr_xor (a b : BitVec 128) : (a ^^^ b) >>> 64 = a >>> 64 ^^^ b >>> 64 :=
  BitVec.ushiftRight_xor_distrib a b 64

theorem fold_xor (a b : BitVec 128) : fold (a ^^^ b) = fold a ^^^ fold b := by
  simp only [fold, shl2d_xor]
  ac_rfl

theorem shift_xor (a b : BitVec 128) : shift (a ^^^ b) = shift a ^^^ shift b := by
  simp only [shift, ushr2d_xor]
  ac_rfl

theorem reduce_xor (a b c d : BitVec 128) :
    reduce (a ^^^ b) (c ^^^ d) = reduce a c ^^^ reduce b d := by
  simp only [reduce, fold_xor, shift_xor, shl_xor, shr_xor]
  bv_decide (config := { acNf := true })

theorem reduce_split {x y a b c d : BitVec 128} (hx : x = a ^^^ b)
    (hy : y = c ^^^ d) : reduce x y = reduce a c ^^^ reduce b d := by
  rw [hx, hy, reduce_xor]

/-- Distributes exclusive or over the operations of `F` down to the operands of
`clmul`, and compares the sums of the products. -/
macro "linear_tac" : tactic => `(tactic| (
  intro a b
  simp only [F, core, twist_xor, swap_xor, kar_xor, lo_xor, hi_xor,
    Isakit.clmul_xor_left, Isakit.clmul_xor_right]
  apply reduce_split <;> bv_decide (config := { acNf := true })))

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

end AwsLc.GcmGmultClmul
