import Isakit
import AwsLcProofs.Bits

/-!
Quadwords and blocks in consecutive locations of memory, and quadwords that
an instruction stores as two doublewords.
-/

namespace AwsLc

open Isakit

/-- The quadwords at `a`, `a + 16`, and so on. -/
def readTable (m : Memory) (a : BitVec 64) : Nat → List (BitVec 128)
  | 0 => []
  | n + 1 => m.read a 128 :: readTable m (a + 16#64) n

/-- The `n` blocks at `p`, each with the byte at its lowest address most
significant, as `AwsLc.GHASH` represents a block. -/
def blocks (m : Memory) (p : BitVec 64) (n : Nat) : List (BitVec 128) :=
  (readTable m p n).map bswap

theorem readTable_add (m : Memory) (p : BitVec 64) (a b : Nat) :
    readTable m p (a + b) =
      readTable m p a ++ readTable m (p + BitVec.ofNat 64 (16 * a)) b := by
  induction a generalizing p with
  | zero => simp [readTable]
  | succ a ih =>
    rw [Nat.add_right_comm, readTable, readTable, ih, List.cons_append]
    congr 3
    bv_omega

theorem blocks_add (m : Memory) (p : BitVec 64) (a b : Nat) :
    blocks m p (a + b) = blocks m p a ++ blocks m (p + BitVec.ofNat 64 (16 * a)) b := by
  simp only [blocks, readTable_add, List.map_append]

/-- Two doublewords stored at `a` and `a + 8` read back as a quadword. -/
theorem read_write_pair (m : Memory) (a x y : BitVec 64) :
    ((m.write a 64 x).write (a + 8#64) 64 y).read a 128 = y ++ x := by
  have h : ∀ m' : Memory, m'.read a 128 = m'.read (a + 8#64) 64 ++ m'.read a 64 :=
    fun m' => Memory.read_append m' a 64 64 (by decide)
  rw [h]
  simp (disch := first | decide | bv_omega) only [Memory.read_write_same,
    Memory.read_write_of_disjoint]

/-- Two doublewords stored at `a` and `a + 8` leave the bytes outside them. -/
theorem write_pair_apply (m : Memory) (a b x y : BitVec 64) (h : 16#64 ≤ b - a) :
    (m.write a 64 x).write (a + 8#64) 64 y b = m b := by
  rw [Memory.write_apply_of_le (by bv_omega), Memory.write_apply_of_le (by bv_omega)]

/-- Proves that a program may access a range of bytes, from hypotheses that it
may access ranges holding it. -/
macro "covers_tac" "[" hs:term,* "]" : tactic => `(tactic| first
  | assumption
  $[| (refine Covers.part $hs ?_; bv_omega)]*)

/-- Proves that accesses are safe from the ranges that the program may access. -/
macro "safe_tac" "[" hs:term,* "]" : tactic => `(tactic| (
  repeat' apply And.intro
  all_goals covers_tac [$hs,*]))

end AwsLc
