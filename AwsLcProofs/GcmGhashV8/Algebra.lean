import AwsLcProofs.GcmGhashV8.Exec
import AwsLcProofs.Specs.GHASHAssoc

/-!
The values that `gcm_ghash_v8` and `gcm_ghash_v8_4x` compute are sums of
products of GHASH. The reduction is linear in the unreduced products, and
the reduction of the unreduced products of a block and a twisted power of the
hash key is the product of the block and the power, which holds because both
are linear in each argument and agree on every pair of unit vectors.
-/

namespace AwsLc.GcmGhashV8

open GHASH

/-! The unreduced products of Karatsuba multiplication of a block `a` by a
twisted power of the hash key `t`, with the sum of the doublewords of the
power `c` for the middle product. -/

/-- The product of the low doublewords. -/
def kl (t a : BitVec 128) : BitVec 128 := Isakit.clmul 128 (lo t) (lo a)

/-- The product of the high doublewords. -/
def kh (t a : BitVec 128) : BitVec 128 := Isakit.clmul 128 (hi t) (hi a)

/-- The product of the sums of the doublewords. -/
def km (c : BitVec 64) (a : BitVec 128) : BitVec 128 := Isakit.clmul 128 c (kar a)

theorem lo_xor_swap (r : BitVec 128) : lo (r ^^^ swap r) = kar (swap r) := by
  simp only [lo, hi, swap, kar]
  bv_decide

theorem hi_xor_swap (r : BitVec 128) : hi (r ^^^ swap r) = kar (swap r) := by
  simp only [lo, hi, swap, kar]
  bv_decide

theorem hi_swap_xor (a : BitVec 128) : hi (swap a ^^^ a) = kar a := by
  simp only [lo, hi, swap, kar]
  bv_decide

theorem pL_eq (t r : BitVec 128) : pL t r = kl t (swap r) := rfl

theorem pH_eq (t r : BitVec 128) : pH t r = kh t (swap r) := rfl

theorem pML_eq (k r : BitVec 128) : pML k r = km (lo k) (swap r) := by
  rw [pML, lo_xor_swap, km]

theorem pMH_eq (k r : BitVec 128) : pMH k r = km (hi k) (swap r) := by
  rw [pMH, hi_xor_swap, km]

theorem red'_eq (v0 v2 v1 v19 : BitVec 128) : red' v0 v2 v1 v19 = red v0 v2 v1 v19 := by
  simp only [red', red]
  bv_decide

/-- The reduction is linear, which distributing exclusive or over its
operations down to the operands of `clmul` shows. -/
theorem red_linear (a b c a' b' c' v : BitVec 128) :
    red (a ^^^ a') (b ^^^ b') (c ^^^ c') v = red a b c v ^^^ red a' b' c' v := by
  simp only [red, swap_xor, lo_xor, hi_xor, lo_append, hi_append,
    Isakit.clmul_xor_left]
  simp only [swap, lo, hi]
  bv_decide (config := { acNf := true, timeout := 300 })

/-- The reduction of the unreduced products of `a` and the twisted power `Q`. -/
def F (a Q : BitVec 128) : BitVec 128 :=
  red (kl (twist Q) a) (kh (twist Q) a) (km (kar (twist Q)) a) C0

theorem F_linear_left (Q : BitVec 128) : Linear (F · Q) := by
  intro a b
  simp only [F, kl, kh, km, lo_xor, hi_xor, kar_xor, Isakit.clmul_xor_right]
  exact red_linear _ _ _ _ _ _ _

theorem F_linear_right (a : BitVec 128) : Linear (F a) := by
  intro P Q
  simp only [F, kl, kh, km, twist_xor, lo_xor, hi_xor, kar_xor, Isakit.clmul_xor_left]
  exact red_linear _ _ _ _ _ _ _

/-- The reduction and the product agree on every pair of unit vectors, which
the compiled evaluator checks. -/
theorem F_unit : ∀ i < 128, ∀ j < 128, F (unit i) (unit j) = mul (unit i) (unit j) := by
  native_decide

theorem F_eq (a Q : BitVec 128) : F a Q = mul a Q :=
  bilinear_ext F_linear_left F_linear_right mul_linear_left mul_linear_right F_unit a Q

/-- The reduction of the unreduced products of `a` and the twisted power `Q`
is the product of `a` and `Q`. -/
theorem red_eq_mul (a Q : BitVec 128) :
    red (kl (twist Q) a) (kh (twist Q) a) (km (kar (twist Q)) a) C0 = mul a Q :=
  F_eq a Q

/-! The powers of the hash key in the table of `gcm_init_v8`. -/

/-- The square of the hash key. -/
def P2 (H : BitVec 128) : BitVec 128 := mul H H

/-- The cube of the hash key. -/
def P3 (H : BitVec 128) : BitVec 128 := mul (P2 H) H

/-- The fourth power of the hash key. -/
def P4 (H : BitVec 128) : BitVec 128 := mul (P2 H) (P2 H)

theorem mul_xor_left (a b c : BitVec 128) : mul (a ^^^ b) c = mul a c ^^^ mul b c :=
  mul_linear_left c a b

theorem ghash_append (H Y : BitVec 128) (l l' : List (BitVec 128)) :
    ghash H Y (l ++ l') = ghash H (ghash H Y l) l' :=
  List.foldl_append

theorem xor_left_comm (a b c : BitVec 128) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a, BitVec.xor_assoc]

theorem ghash_one (H Y b0 : BitVec 128) : ghash H Y [b0] = mul (b0 ^^^ Y) H := by
  simp only [ghash, List.foldl, BitVec.xor_comm]

theorem ghash_two (H Y b0 b1 : BitVec 128) :
    ghash H Y [b0, b1] = mul (b0 ^^^ Y) (P2 H) ^^^ mul b1 H := by
  simp only [ghash, List.foldl, P2, mul_xor_left, mul_assoc]
  ac_rfl

theorem ghash_three (H Y b0 b1 b2 : BitVec 128) :
    ghash H Y [b0, b1, b2] =
      mul (b0 ^^^ Y) (P3 H) ^^^ mul b1 (P2 H) ^^^ mul b2 H := by
  simp only [ghash, List.foldl, P2, P3, mul_xor_left, mul_assoc]
  ac_rfl

theorem ghash_four (H Y b0 b1 b2 b3 : BitVec 128) :
    ghash H Y [b0, b1, b2, b3] =
      mul (b0 ^^^ Y) (P4 H) ^^^ mul b1 (P3 H) ^^^ mul b2 (P2 H) ^^^ mul b3 H := by
  simp only [ghash, List.foldl, P2, P3, P4, mul_xor_left, mul_assoc]
  ac_rfl

/-- Writes the unreduced products of a value as sums of the unreduced
products of blocks and twisted powers, reduces each, and compares the sums of
the products with GHASH of the blocks. -/
macro "ghash_tac" : tactic => `(tactic| (
  simp only [accLo, accHi, accMid, pL_eq, pH_eq, pML_eq, pMH_eq, ← swap_xor,
    swap_swap, lo_append, hi_append, red_linear, red_eq_mul, ghash_one,
    ghash_two, ghash_three, ghash_four, BitVec.xor_comm, BitVec.xor_assoc,
    xor_left_comm]))

/-- The odd block of `gcm_ghash_v8` hashes one block. -/
theorem tail_eq (H X b : BitVec 128) :
    tail X b (swap b) C0 (twist H) (kar (twist (P2 H)) ++ kar (twist H)) =
      ghash H X [b] := by
  have h : lo (swap b ^^^ swap X ^^^ (b ^^^ X)) = kar (b ^^^ X) := by
    simp only [lo, hi, swap, kar]
    bv_decide
  simp only [tail, h, lo_append]
  exact (red_eq_mul (b ^^^ X) H).trans (by rw [BitVec.xor_comm]; rfl)

/-- The loop of `gcm_ghash_v8` hashes two blocks. -/
theorem pair_eq (H X b0 b1 : BitVec 128) :
    pair X b0 (swap b1) C0 (twist H) (kar (twist (P2 H)) ++ kar (twist H))
      (twist (P2 H)) = ghash H X [b0, b1] := by
  have hl (t a : BitVec 128) : Isakit.clmul 128 (lo t) (lo a) = kl t a := rfl
  have hh (t a : BitVec 128) : Isakit.clmul 128 (hi t) (hi a) = kh t a := rfl
  have hm (c : BitVec 64) (a : BitVec 128) : Isakit.clmul 128 c (kar a) = km c a := rfl
  simp only [pair, red'_eq, hi_swap_xor, hi_append, hl, hh, hm]
  ghash_tac

/-- An iteration of the loop of `gcm_ghash_v8_4x` hashes four blocks. -/
theorem group_eq (H Y b0 b1 b2 b3 : BitVec 128) :
    red (pL (twist (P4 H)) (swap b0 ^^^ swap Y) ^^^
        accLo (swap b1) (swap b2) (swap b3) (twist H) (twist (P2 H)) (twist (P3 H)))
      (pH (twist (P4 H)) (swap b0 ^^^ swap Y) ^^^
        accHi (swap b1) (swap b2) (swap b3) (twist H) (twist (P2 H)) (twist (P3 H)))
      (pMH (kar (twist (P4 H)) ++ kar (twist (P3 H))) (swap b0 ^^^ swap Y) ^^^
        accMid (swap b1) (swap b2) (swap b3) (kar (twist (P2 H)) ++ kar (twist H))
          (kar (twist (P4 H)) ++ kar (twist (P3 H)))) C0 =
      ghash H Y [b0, b1, b2, b3] := by
  ghash_tac

/-- The last block of `gcm_ghash_v8_4x`. -/
theorem tail1_eq (H Y b0 : BitVec 128) :
    red (pL (twist H) (swap b0 ^^^ swap Y)) (pH (twist H) (swap b0 ^^^ swap Y))
      (pML (kar (twist (P2 H)) ++ kar (twist H)) (swap b0 ^^^ swap Y)) C0 =
      ghash H Y [b0] := by
  ghash_tac

/-- The last two blocks of `gcm_ghash_v8_4x`. -/
theorem tail2_eq (H Y b0 b1 : BitVec 128) :
    red (pL (twist (P2 H)) (swap b0 ^^^ swap Y) ^^^ pL (twist H) (swap b1))
      (pH (twist (P2 H)) (swap b0 ^^^ swap Y) ^^^ pH (twist H) (swap b1))
      (pMH (kar (twist (P2 H)) ++ kar (twist H)) (swap b0 ^^^ swap Y) ^^^
        pML (kar (twist (P2 H)) ++ kar (twist H)) (swap b1)) C0 =
      ghash H Y [b0, b1] := by
  ghash_tac

/-- The last three blocks of `gcm_ghash_v8_4x`. -/
theorem tail3_eq (H Y b0 b1 b2 : BitVec 128) :
    red (pL (twist (P3 H)) (swap b0 ^^^ swap Y) ^^^
        (pL (twist H) (swap b2) ^^^ pL (twist (P2 H)) (swap b1)))
      (pH (twist (P3 H)) (swap b0 ^^^ swap Y) ^^^
        (pH (twist H) (swap b2) ^^^ pH (twist (P2 H)) (swap b1)))
      (pML (kar (twist (P4 H)) ++ kar (twist (P3 H))) (swap b0 ^^^ swap Y) ^^^
        (pML (kar (twist (P2 H)) ++ kar (twist H)) (swap b2) ^^^
          pMH (kar (twist (P2 H)) ++ kar (twist H)) (swap b1))) C0 =
      ghash H Y [b0, b1, b2] := by
  ghash_tac

end AwsLc.GcmGhashV8
