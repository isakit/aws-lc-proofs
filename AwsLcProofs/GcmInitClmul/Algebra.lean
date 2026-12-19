import AwsLcProofs.GcmInitClmul.Exec
import AwsLcProofs.GcmGmultClmul.Algebra
import AwsLcProofs.Specs.GHASHAssoc
import AwsLcProofs.Specs.HTable

/-!
The values that `gcm_init_clmul` stores are the table of GHASH. Its first value
is the twisted hash key, and each multiplication, which is that of
`gcm_gmult_clmul`, takes a twisted power to the next.
-/

namespace AwsLc.GcmInitClmul

open GHASH
open GcmGmultClmul (core)

theorem twistImpl_eq (H : BitVec 128) :
    twistImpl (swap H) 0xc2000000000000000000000000000001#128 = twist H := by
  simp only [twistImpl, swap_swap, twist, gt4s, dup4s, word, shl2d, ushr2d, hi, lo]
  bv_decide

theorem vstep_twist (H : BitVec 128) : vstep (twist H) = H := by
  simp only [vstep, twist, R]
  bv_decide

theorem twist_vstep (H : BitVec 128) : twist (vstep H) = H := by
  simp only [vstep, twist, R]
  bv_decide

theorem mul_twist (P H : BitVec 128) : mul (twist P) H = twist (mul P H) := by
  rw [← twist_vstep (mul (twist P) H), ← mul_vstep, vstep_twist]

theorem core_twist (P H : BitVec 128) :
    core (twist P) (twist H) (kar (twist H)) = twist (mul P H) := by
  rw [← mul_twist, ← GcmGmultClmul.F_eq_mul, GcmGmultClmul.F]

theorem lo_swap_xor (x : BitVec 128) : lo (swap x ^^^ x) = kar x := by
  simp only [lo, swap, kar, hi]
  bv_decide

theorem hi_swap_xor (x : BitVec 128) : hi (swap x ^^^ x) = kar x := by
  simp only [lo, swap, kar, hi]
  bv_decide

theorem values_eq (H : BitVec 128) : values (twist H) = clmulTable H := by
  simp only [values, lo_swap_xor, hi_swap_xor, core_twist, clmulTable, powers,
    List.map, mul_assoc]

end AwsLc.GcmInitClmul
