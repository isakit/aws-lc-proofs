import AwsLcProofs.GcmGmultV8.Insts

/-!
The execution of `gcm_gmult_v8` from its entry to its return, as the
composition of the effects of its instructions.
-/

namespace AwsLc.GcmGmultV8

open Model GHASH Isakit

/-- The value that `gcm_gmult_v8` stores for the quadwords `xi` at `x0`, and
`h0` and `h1` at `x1`, written with one binding for each instruction between
the loads and the store. -/
def impl (xi h0 h1 : BitVec 128) : BitVec 128 :=
  let c : BitVec 128 := shl57 e1s
  let v20 : BitVec 128 := swap h0
  let v17 : BitVec 128 := rev64 xi
  let v3 : BitVec 128 := swap v17
  let v0 : BitVec 128 := clmul (lo v20) (lo v3)
  let v17 : BitVec 128 := v17 ^^^ v3
  let v2 : BitVec 128 := clmul (hi v20) (hi v3)
  let v1 : BitVec 128 := clmul (lo h1) (lo v17)
  let v17 : BitVec 128 := lo v2 ++ hi v0
  let v18 : BitVec 128 := v0 ^^^ v2
  let v1 : BitVec 128 := v1 ^^^ v17
  let v1 : BitVec 128 := v1 ^^^ v18
  let v18 : BitVec 128 := clmul (lo v0) (lo c)
  let v2 : BitVec 128 := hi v2 ++ hi v1
  let v1 : BitVec 128 := lo v0 ++ lo v1
  let v0 : BitVec 128 := v1 ^^^ v18
  let v18 : BitVec 128 := swap v0
  let v0 : BitVec 128 := clmul (lo v0) (lo c)
  let v18 : BitVec 128 := v18 ^^^ v2
  let v0 : BitVec 128 := v0 ^^^ v18
  swap (rev64 v0)

theorem V_setV_same (s : State) (i : BitVec 5) (v : BitVec 128) :
    V (setV s i v) i = v := by
  simp only [V, setV, Isakit.update_same]
  bv_decide

theorem V_setV_other (s : State) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    V (setV s i v) j = V s j := by
  simp [V, setV, Isakit.update_other _ _ h]

theorem low128_append (v : BitVec 128) : (0#1920 ++ v).extractLsb' 0 128 = v := by
  bv_decide

/-- Two doublewords stored at `a` and `a + 8` read back as a quadword. -/
theorem read_write_pair (m : Memory) (a x y : BitVec 64) :
    ((m.write a 64 x).write (a + 8#64) 64 y).read a 128 = y ++ x := by
  rw [read_128]
  simp (disch := first | decide | bv_omega) only [Memory.read_write_same,
    Memory.read_write_of_disjoint]

/-- Runs instructions of the program, rewriting the instruction at the PC with
its effect, and reads the vector registers through the writes. -/
macro "exec_simp" : tactic => `(tactic| (
  simp only [run, stepi, stepAdvance, isakit_exec,
    ld1_v17_x0, movi_v19, ld1_v20_v21_x1, ext_v20_v20, shl_v19, rev64_v17,
    ext_v3_v17, pmull_v0_v20_v3, eor_v17_v17_v3, pmull2_v2_v20_v3,
    pmull_v1_v21_v17, ext_v17_v0_v2, eor_v18_v0_v2, eor_v1_v1_v17,
    eor_v1_v1_v18, pmull_v18_v0_v19, mov_v2_d0_v1_d1, mov_v1_d1_v0_d0,
    eor_v0_v1_v18, ext_v18_v0, pmull_v0_v0_v19, eor_v18_v18_v2,
    eor_v0_v0_v18, rev64_v0, ext_v0_v0, st1_v0_x0, setV, V,
    Isakit.update_apply, low128_append, BitVec.reduceEq, reduceIte])
  )

theorem run_eq (base : BitVec 64) (s : State) (m : Memory) (h_pc : s.PC = base)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9) :
    let r := run base program.length s m
    r.outcome = .Retired ∧ r.state.PC = s.R 30#5 ∧ r.state.R = s.R ∧
    r.env.read (s.R 0#5) 128 =
      impl (m.read (s.R 0#5) 128) (m.read (s.R 1#5) 128)
        (m.read (s.R 1#5 + 16#64) 128) ∧
    (∀ a, 16#64 ≤ a - s.R 0#5 → r.env a = m a) ∧
    ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 17#5, 18#5, 19#5, 20#5, 21#5] →
      r.state.Z i = s.Z i := by
  subst h_pc
  exec_simp
  simp only [ret, h_lr, reduceCtorEq, reduceIte, read_write_pair,
    hi_append_lo, true_and]
  refine ⟨rfl, fun a h => ?_, fun i hi => ?_⟩
  · rw [Memory.write_apply_of_le (by bv_omega),
      Memory.write_apply_of_le (by bv_omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
  simp [hi]

end AwsLc.GcmGmultV8
