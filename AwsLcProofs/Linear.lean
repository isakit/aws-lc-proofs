import Std.Tactic.BVDecide

/-!
Maps on 128-bit vectors that distribute over exclusive or are linear over
GF(2), so that two such maps are equal when they agree on the unit vectors.
-/

namespace AwsLc

/-- The unit vector with bit `i` set. -/
def unit (i : Nat) : BitVec 128 := 1#128 <<< i

/-- A map that distributes over exclusive or. -/
def Linear (f : BitVec 128 → BitVec 128) : Prop :=
  ∀ a b, f (a ^^^ b) = f a ^^^ f b

/-- The sum of the unit vectors of the bits of `x` in `l`, with each image
under `f`. -/
def expand (f : BitVec 128 → BitVec 128) (x : BitVec 128) (l : List Nat)
    (acc : BitVec 128) : BitVec 128 :=
  l.foldl (fun acc i => acc ^^^ (if x.getLsbD i then f (unit i) else 0#128)) acc

theorem Linear.map_zero {f : BitVec 128 → BitVec 128} (h : Linear f) :
    f 0#128 = 0#128 := by
  have e := h 0#128 0#128
  simp only [BitVec.xor_self] at e
  generalize f 0#128 = y at e
  bv_decide

theorem Linear.map_expand {f : BitVec 128 → BitVec 128} (h : Linear f)
    (x : BitVec 128) (l : List Nat) (acc : BitVec 128) :
    f (expand id x l acc) = expand f x l (f acc) := by
  induction l generalizing acc with
  | nil => rfl
  | cons i l ih =>
    simp only [expand, List.foldl_cons] at ih ⊢
    rw [ih, h]
    split <;> simp [h.map_zero]

theorem expand_congr {f g : BitVec 128 → BitVec 128} (x : BitVec 128)
    (l : List Nat) (acc : BitVec 128) (h : ∀ i ∈ l, f (unit i) = g (unit i)) :
    expand f x l acc = expand g x l acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons i l ih =>
    simp only [expand, List.foldl_cons] at ih ⊢
    rw [h i List.mem_cons_self]
    exact ih _ (fun j hj => h j (List.mem_cons_of_mem i hj))

set_option maxRecDepth 10000 in
theorem expand_id (x : BitVec 128) : expand id x (List.range 128) 0#128 = x := by
  simp only [expand, unit, id, List.range, List.range.loop, List.foldl]
  bv_decide

theorem Linear.ext {f g : BitVec 128 → BitVec 128} (hf : Linear f)
    (hg : Linear g) (h : ∀ i < 128, f (unit i) = g (unit i)) (x : BitVec 128) :
    f x = g x := by
  rw [← expand_id x, hf.map_expand, hg.map_expand, hf.map_zero, hg.map_zero]
  exact expand_congr x _ _ (fun i hi => h i (List.mem_range.mp hi))

/-- Two maps that are linear in each argument are equal when they agree on
every pair of unit vectors. -/
theorem bilinear_ext {f g : BitVec 128 → BitVec 128 → BitVec 128}
    (hf1 : ∀ y, Linear (f · y)) (hf2 : ∀ x, Linear (f x))
    (hg1 : ∀ y, Linear (g · y)) (hg2 : ∀ x, Linear (g x))
    (h : ∀ i < 128, ∀ j < 128, f (unit i) (unit j) = g (unit i) (unit j))
    (x y : BitVec 128) : f x y = g x y := by
  refine Linear.ext (hf2 x) (hg2 x) (fun j hj => ?_) y
  exact Linear.ext (hf1 (unit j)) (hg1 (unit j)) (fun i hi => h i hi j hj) x

end AwsLc
