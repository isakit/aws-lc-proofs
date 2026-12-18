import AwsLcProofs.GcmGmultV8.Model
import AwsLcProofs.Specs.GHASH
import Std.Tactic.BVDecide

/-!
The effect of each instruction of `gcm_gmult_v8`, derived from the roots that
isakit specializes from the AArch64 specification.
-/

namespace AwsLc.GcmGmultV8

open Model GHASH Isakit

/-- The low 128 bits of vector register `i`, which hold `Vi`. -/
def V (s : State) (i : BitVec 5) : BitVec 128 := (s.Z i).extractLsb' 0 128

/-- The state with `Vi` set to `v` and the upper bits of the register cleared,
as an instruction of Advanced SIMD writes it. -/
def setV (s : State) (i : BitVec 5) (v : BitVec 128) : State :=
  { s with Z := Isakit.update s.Z i (0#1920 ++ v) }

/-- The bytes 0xe1, which MOVI writes to every byte of a register. The
definition is irreducible so that the execution keeps it symbolic. -/
@[irreducible] def e1s : BitVec 128 := 0xe1e1e1e1e1e1e1e1e1e1e1e1e1e1e1e1#128

/-- Each doubleword shifted left by 57. -/
def shl57 (x : BitVec 128) : BitVec 128 := (hi x <<< 57) ++ (lo x <<< 57)

theorem update_eq_update {f : BitVec 5 → BitVec 2048} {i : BitVec 5}
    {v w : BitVec 2048} : Isakit.update f i v = Isakit.update f i w ↔ v = w := by
  constructor
  · intro h
    simpa using congrFun h i
  · intro h
    rw [h]

theorem update2_eq_update2 {f : BitVec 5 → BitVec 2048} {i j : BitVec 5}
    {a b c d : BitVec 2048} (h : i ≠ j) :
    Isakit.update (Isakit.update f i a) j b =
      Isakit.update (Isakit.update f i c) j d ↔ a = c ∧ b = d := by
  constructor
  · intro e
    have ei := congrFun e i
    have ej := congrFun e j
    simp [Isakit.update, h] at ei ej
    exact ⟨ei, ej⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem lo_low128 (x : BitVec 2048) :
    (x.extractLsb' 0 128).extractLsb' 0 64 = x.extractLsb' 0 64 := by
  bv_decide

theorem hi_low128 (x : BitVec 2048) :
    (x.extractLsb' 0 128).extractLsb' 64 64 = x.extractLsb' 64 64 := by
  bv_decide

/-- The quadword at `a` as its two doublewords. -/
theorem read_128 (m : Memory) (a : BitVec 64) :
    m.read a 128 = m.read (a + 8#64) 64 ++ m.read a 64 :=
  Memory.read_append m a 64 64 (by decide)

/-- Unfolds the helpers of a statement about a root, and leaves the equations
of the values that differ. -/
macro "inst_simp" : tactic => `(tactic| (
  simp only [setV, V, lo, hi, swap, rev64, shl57, memoryEnv_Mem_64, memoryEnv_Mem_set_64,
    read_128, BitVec.add_assoc, BitVec.reduceAdd, Result.mk.injEq,
    State.mk.injEq, update_eq_update, update2_eq_update2, ne_eq,
    BitVec.reduceEq, not_false_eq_true, lo_low128, hi_low128, and_true,
    true_and]))

/-- Proves the statement about a root whose values `bv_decide` can compare. -/
macro "inst_tac" root:ident : tactic => `(tactic| (
  unfold $root
  inst_simp
  all_goals bv_decide (config := { timeout := 300 })))

set_option hygiene false in
/-- Proves the statement about a root of PMULL that writes `Vd` with the
product of two doublewords, which `clmul` computes. The theorem names its
state `s` and its memory `m`. -/
macro "pmull_tac" root:ident part:ident d:term : tactic => `(tactic| (
  unfold $root $part
  simp only [setV, V, lo, hi]
  refine congrArg (fun v => Result.mk Outcome.Retired
    { s with Z := Isakit.update s.Z $d ((0#1920) ++ v) } m) ?_
  simp only [clmul, clmulStep, List.range, List.range.loop, List.foldl]
  bv_decide (config := { timeout := 300 })))

theorem ld1_v17_x0 (s : State) (m : Memory) :
    w4c407c11 s m 0x4c407c11#32 =
      ⟨.Retired, setV s 17#5 (m.read (s.R 0#5) 128), m⟩ := by
  inst_tac w4c407c11

theorem movi_v19 (s : State) (m : Memory) :
    w4f07e433 s m 0x4f07e433#32 =
      ⟨.Retired, setV s 19#5 e1s, m⟩ := by
  unfold e1s
  inst_tac w4f07e433

theorem ld1_v20_v21_x1 (s : State) (m : Memory) :
    w4c40ac34 s m 0x4c40ac34#32 =
      ⟨.Retired, setV (setV s 20#5 (m.read (s.R 1#5) 128))
        21#5 (m.read (s.R 1#5 + 16#64) 128), m⟩ := by
  inst_tac w4c40ac34

theorem ext_v20_v20 (s : State) (m : Memory) :
    w6e144294 s m 0x6e144294#32 =
      ⟨.Retired, setV s 20#5 (swap (V s 20#5)), m⟩ := by
  inst_tac w6e144294

theorem shl_v19 (s : State) (m : Memory) :
    w4f795673 s m 0x4f795673#32 =
      ⟨.Retired, setV s 19#5 (shl57 (V s 19#5)), m⟩ := by
  inst_tac w4f795673

theorem rev64_v17 (s : State) (m : Memory) :
    w4e200a31 s m 0x4e200a31#32 =
      ⟨.Retired, setV s 17#5 (rev64 (V s 17#5)), m⟩ := by
  inst_tac w4e200a31

theorem ext_v3_v17 (s : State) (m : Memory) :
    w6e114223 s m 0x6e114223#32 =
      ⟨.Retired, setV s 3#5 (swap (V s 17#5)), m⟩ := by
  inst_tac w6e114223

theorem pmull_v0_v20_v3 (s : State) (m : Memory) :
    w0ee3e280 s m 0x0ee3e280#32 =
      ⟨.Retired, setV s 0#5 (clmul (lo (V s 20#5)) (lo (V s 3#5))), m⟩ := by
  pmull_tac w0ee3e280 w0ee3e280.part1 (0#5)

theorem eor_v17_v17_v3 (s : State) (m : Memory) :
    w6e231e31 s m 0x6e231e31#32 =
      ⟨.Retired, setV s 17#5 (V s 17#5 ^^^ V s 3#5), m⟩ := by
  inst_tac w6e231e31

theorem pmull2_v2_v20_v3 (s : State) (m : Memory) :
    w4ee3e282 s m 0x4ee3e282#32 =
      ⟨.Retired, setV s 2#5 (clmul (hi (V s 20#5)) (hi (V s 3#5))), m⟩ := by
  pmull_tac w4ee3e282 w4ee3e282.part1 (2#5)

theorem pmull_v1_v21_v17 (s : State) (m : Memory) :
    w0ef1e2a1 s m 0x0ef1e2a1#32 =
      ⟨.Retired, setV s 1#5 (clmul (lo (V s 21#5)) (lo (V s 17#5))), m⟩ := by
  pmull_tac w0ef1e2a1 w0ef1e2a1.part1 (1#5)

theorem ext_v17_v0_v2 (s : State) (m : Memory) :
    w6e024011 s m 0x6e024011#32 =
      ⟨.Retired, setV s 17#5 (lo (V s 2#5) ++ hi (V s 0#5)), m⟩ := by
  inst_tac w6e024011

theorem eor_v18_v0_v2 (s : State) (m : Memory) :
    w6e221c12 s m 0x6e221c12#32 =
      ⟨.Retired, setV s 18#5 (V s 0#5 ^^^ V s 2#5), m⟩ := by
  inst_tac w6e221c12

theorem eor_v1_v1_v17 (s : State) (m : Memory) :
    w6e311c21 s m 0x6e311c21#32 =
      ⟨.Retired, setV s 1#5 (V s 1#5 ^^^ V s 17#5), m⟩ := by
  inst_tac w6e311c21

theorem eor_v1_v1_v18 (s : State) (m : Memory) :
    w6e321c21 s m 0x6e321c21#32 =
      ⟨.Retired, setV s 1#5 (V s 1#5 ^^^ V s 18#5), m⟩ := by
  inst_tac w6e321c21

theorem pmull_v18_v0_v19 (s : State) (m : Memory) :
    w0ef3e012 s m 0x0ef3e012#32 =
      ⟨.Retired, setV s 18#5 (clmul (lo (V s 0#5)) (lo (V s 19#5))), m⟩ := by
  pmull_tac w0ef3e012 w0ef3e012.part1 (18#5)

theorem mov_v2_d0_v1_d1 (s : State) (m : Memory) :
    w6e084422 s m 0x6e084422#32 =
      ⟨.Retired, setV s 2#5 (hi (V s 2#5) ++ hi (V s 1#5)), m⟩ := by
  inst_tac w6e084422

theorem mov_v1_d1_v0_d0 (s : State) (m : Memory) :
    w6e180401 s m 0x6e180401#32 =
      ⟨.Retired, setV s 1#5 (lo (V s 0#5) ++ lo (V s 1#5)), m⟩ := by
  inst_tac w6e180401

theorem eor_v0_v1_v18 (s : State) (m : Memory) :
    w6e321c20 s m 0x6e321c20#32 =
      ⟨.Retired, setV s 0#5 (V s 1#5 ^^^ V s 18#5), m⟩ := by
  inst_tac w6e321c20

theorem ext_v18_v0 (s : State) (m : Memory) :
    w6e004012 s m 0x6e004012#32 =
      ⟨.Retired, setV s 18#5 (swap (V s 0#5)), m⟩ := by
  inst_tac w6e004012

theorem pmull_v0_v0_v19 (s : State) (m : Memory) :
    w0ef3e000 s m 0x0ef3e000#32 =
      ⟨.Retired, setV s 0#5 (clmul (lo (V s 0#5)) (lo (V s 19#5))), m⟩ := by
  pmull_tac w0ef3e000 w0ef3e000.part1 (0#5)

theorem eor_v18_v18_v2 (s : State) (m : Memory) :
    w6e221e52 s m 0x6e221e52#32 =
      ⟨.Retired, setV s 18#5 (V s 18#5 ^^^ V s 2#5), m⟩ := by
  inst_tac w6e221e52

theorem eor_v0_v0_v18 (s : State) (m : Memory) :
    w6e321c00 s m 0x6e321c00#32 =
      ⟨.Retired, setV s 0#5 (V s 0#5 ^^^ V s 18#5), m⟩ := by
  inst_tac w6e321c00

theorem rev64_v0 (s : State) (m : Memory) :
    w4e200800 s m 0x4e200800#32 =
      ⟨.Retired, setV s 0#5 (rev64 (V s 0#5)), m⟩ := by
  inst_tac w4e200800

theorem ext_v0_v0 (s : State) (m : Memory) :
    w6e004000 s m 0x6e004000#32 =
      ⟨.Retired, setV s 0#5 (swap (V s 0#5)), m⟩ := by
  inst_tac w6e004000

theorem st1_v0_x0 (s : State) (m : Memory) :
    w4c007c00 s m 0x4c007c00#32 =
      ⟨.Retired, s, (m.write (s.R 0#5) 64 (lo (V s 0#5))).write
        (s.R 0#5 + 8#64) 64 (hi (V s 0#5))⟩ := by
  inst_tac w4c007c00

/-- RET to a link register that holds an address in the lower half of the
address space with a zero top byte. -/
theorem ret (s : State) (m : Memory) (h : (s.R 30#5).extractLsb' 55 9 = 0#9) :
    wd65f03c0 s m 0xd65f03c0#32 =
      ⟨.Retired, { s with BTypeNext := 0#2, Branchtypetaken := .BranchType_RET,
                          PC := s.R 30#5 }, m⟩ := by
  inst_tac wd65f03c0

end AwsLc.GcmGmultV8
