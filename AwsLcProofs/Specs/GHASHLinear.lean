import AwsLcProofs.Specs.GHASH
import AwsLcProofs.Linear

/-!
The carry-less product and the multiplication of GHASH distribute over
exclusive or in each argument.
-/

namespace AwsLc.GHASH

theorem xor_ite_xor (b c : Bool) (x y t : BitVec 128) :
    (if (b ^^ c) = true then x ^^^ y ^^^ t else x ^^^ y) =
      (if b = true then x ^^^ t else x) ^^^ (if c = true then y ^^^ t else y) := by
  cases b <;> cases c <;> simp only [Bool.xor, reduceIte, Bool.false_eq_true] <;>
    bv_decide

theorem clmul_xor_left (a b c : BitVec 64) :
    clmul (a ^^^ b) c = clmul a c ^^^ clmul b c := by
  suffices h : ∀ (l : List Nat) (x y : BitVec 128),
      l.foldl (clmulStep (a ^^^ b) c) (x ^^^ y) =
        l.foldl (clmulStep a c) x ^^^ l.foldl (clmulStep b c) y by
    have h := h (List.range 64) 0#128 0#128
    rwa [BitVec.xor_self] at h
  intro l
  induction l with
  | nil => intro x y; rfl
  | cons i l ih =>
    intro x y
    simp only [List.foldl_cons, clmulStep, BitVec.getLsbD_xor]
    rw [← ih, xor_ite_xor]

theorem clmul_xor_right (a b c : BitVec 64) :
    clmul a (b ^^^ c) = clmul a b ^^^ clmul a c := by
  suffices h : ∀ (l : List Nat) (x y : BitVec 128),
      l.foldl (clmulStep a (b ^^^ c)) (x ^^^ y) =
        l.foldl (clmulStep a b) x ^^^ l.foldl (clmulStep a c) y by
    have h := h (List.range 64) 0#128 0#128
    rwa [BitVec.xor_self] at h
  intro l
  induction l with
  | nil => intro x y; rfl
  | cons i l ih =>
    intro x y
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    simp only [clmulStep, BitVec.setWidth_xor, BitVec.shiftLeft_xor_distrib]
    generalize b.setWidth 128 <<< i = s
    generalize c.setWidth 128 <<< i = t
    split <;> bv_decide

theorem twist_xor (a b : BitVec 128) : twist (a ^^^ b) = twist a ^^^ twist b := by
  simp only [twist]
  split <;> split <;> split <;> bv_decide

theorem vstep_xor (v w : BitVec 128) : vstep (v ^^^ w) = vstep v ^^^ vstep w := by
  simp only [vstep, R]
  split <;> split <;> split <;> bv_decide

theorem mul_linear_left (Y : BitVec 128) : Linear (mul · Y) := by
  intro a b
  suffices h : ∀ (l : List Nat) (x y v : BitVec 128),
      (l.foldl (mulStep (a ^^^ b)) (x ^^^ y, v)) =
        ((l.foldl (mulStep a) (x, v)).1 ^^^ (l.foldl (mulStep b) (y, v)).1,
          (l.foldl (mulStep a) (x, v)).2) ∧
      (l.foldl (mulStep a) (x, v)).2 = (l.foldl (mulStep b) (y, v)).2 by
    have := (h (List.range 128) 0#128 0#128 Y).1
    simp only [BitVec.xor_self] at this
    simp only [mul, this]
  intro l
  induction l with
  | nil => intro x y v; simp
  | cons i l ih =>
    intro x y v
    simp only [List.foldl_cons, mulStep, BitVec.getLsbD_xor]
    rw [xor_ite_xor]
    exact ih _ _ _

theorem mul_linear_right (X : BitVec 128) : Linear (mul X) := by
  intro a b
  suffices h : ∀ (l : List Nat) (x y v w : BitVec 128),
      l.foldl (mulStep X) (x ^^^ y, v ^^^ w) =
        ((l.foldl (mulStep X) (x, v)).1 ^^^ (l.foldl (mulStep X) (y, w)).1,
          (l.foldl (mulStep X) (x, v)).2 ^^^ (l.foldl (mulStep X) (y, w)).2) by
    have := h (List.range 128) 0#128 0#128 a b
    simp only [BitVec.xor_self] at this
    simp only [mul, this]
  intro l
  induction l with
  | nil => intro x y v w; rfl
  | cons i l ih =>
    intro x y v w
    simp only [List.foldl_cons, mulStep, vstep_xor]
    rw [← ih]
    congr 2
    split <;> bv_decide

end AwsLc.GHASH
