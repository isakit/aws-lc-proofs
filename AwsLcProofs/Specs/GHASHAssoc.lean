import AwsLcProofs.Specs.GHASHLinear

/-!
The multiplication of GHASH is associative. The product of a unit vector and
`Y` is `Y` after a number of steps of `vstep`, and `vstep` of one factor is
`vstep` of the product, so the products of a unit vector with `mul b c` and
of `mul (unit k) b` with `c` are equal. Both sides are linear in the first
factor, which extends the equation to every first factor.
-/

namespace AwsLc.GHASH

/-- `v` after `n` steps of `vstep`. -/
def vsteps : Nat → BitVec 128 → BitVec 128
  | 0, v => v
  | n + 1, v => vsteps n (vstep v)

theorem vsteps_linear (n : Nat) : Linear (vsteps n) := by
  induction n with
  | zero => intro a b; rfl
  | succ n ih => intro a b; simp only [vsteps, vstep_xor]; exact ih _ _

theorem mul_vstep_unit : ∀ i < 128, ∀ j < 128,
    mul (vstep (unit i)) (unit j) = vstep (mul (unit i) (unit j)) := by
  native_decide

/-- Multiplying `vstep b` by `c` is multiplying `b` by `c` and then `vstep`. -/
theorem mul_vstep (b c : BitVec 128) : mul (vstep b) c = vstep (mul b c) :=
  bilinear_ext (f := fun b c => mul (vstep b) c) (g := fun b c => vstep (mul b c))
    (fun c a b => by simp only [vstep_xor, mul_linear_left c (vstep a) (vstep b)])
    (fun b => mul_linear_right (vstep b))
    (fun c a b => by simp only [mul_linear_left c a b, vstep_xor])
    (fun b a c => by simp only [mul_linear_right b a c, vstep_xor])
    mul_vstep_unit b c

theorem mul_vsteps (n : Nat) (b c : BitVec 128) :
    mul (vsteps n b) c = vsteps n (mul b c) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [vsteps, ih, mul_vstep]

theorem mul_unit_unit : ∀ i < 128, ∀ j < 128,
    mul (unit i) (unit j) = vsteps (127 - i) (unit j) := by
  native_decide

theorem mul_unit (i : Nat) (hi : i < 128) (Y : BitVec 128) :
    mul (unit i) Y = vsteps (127 - i) Y :=
  Linear.ext (mul_linear_right (unit i)) (vsteps_linear _)
    (fun j hj => mul_unit_unit i hi j hj) Y

theorem mul_assoc (a b c : BitVec 128) : mul (mul a b) c = mul a (mul b c) := by
  refine Linear.ext (f := fun a => mul (mul a b) c) (g := fun a => mul a (mul b c))
    (fun x y => ?_) (mul_linear_left (mul b c)) (fun i hi => ?_) a
  · simp only [mul_linear_left b x y, mul_linear_left c (mul x b) (mul y b)]
  · simp only [mul_unit i hi, mul_vsteps]

end AwsLc.GHASH
