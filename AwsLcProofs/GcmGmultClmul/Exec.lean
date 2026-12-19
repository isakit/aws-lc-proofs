import AwsLcProofs.GcmGmultClmul.Insts

/-!
The execution of `gcm_gmult_clmul` from its entry to its return, as the
composition of the effects of its instructions.
-/

namespace AwsLc.GcmGmultClmul

open Model Isakit

/-- The multiple of the polynomial of GHASH that the first phase of the
reduction adds for the low quadword `x`, shifted by a doubleword. -/
def fold (x : BitVec 128) : BitVec 128 :=
  let a := shl2d 5 x
  shl2d 57 (shl2d 1 a ^^^ (x ^^^ a))

/-- The value that the second phase of the reduction adds to the high quadword
for the low quadword `x`. -/
def shift (x : BitVec 128) : BitVec 128 :=
  let c := ushr2d 1 x
  ushr2d 1 (ushr2d 5 c ^^^ (x ^^^ c))

/-- The reduction of the product with the quadwords `x1` and `x0`. -/
def reduce (x1 x0 : BitVec 128) : BitVec 128 :=
  let y := fold x0 <<< 64 ^^^ x0
  shift y ^^^ (x1 ^^^ fold x0 >>> 64 ^^^ y)

/-- The product that `gcm_gmult_clmul` computes for the block `x`, the quadword
`h` at the start of the table, and the doubleword `k` at offset 32. -/
def core (x h : BitVec 128) (k : BitVec 64) : BitVec 128 :=
  let p0 := Isakit.clmul 128 (lo x) (lo h)
  let p1 := Isakit.clmul 128 (hi x) (hi h)
  let q := Isakit.clmul 128 (lo (swap x ^^^ x)) k ^^^ p0 ^^^ p1
  reduce (p1 ^^^ q >>> 64) (p0 ^^^ q <<< 64)

theorem ZMM_setX_other (s : State) {i j : BitVec 5} (v : BitVec 128) (h : j ≠ i) :
    (setX s i v).ZMM j = s.ZMM j := by
  simp only [setX, Isakit.update_other _ _ h]

theorem ZMM_next (s : State) (w : BitVec 120) (n : BitVec 64) :
    (next s w n).ZMM = s.ZMM := rfl

theorem upper_setX (s : State) (i j : BitVec 5) (v : BitVec 128) :
    ((setX s i v).ZMM j).extractLsb' 128 384 = (s.ZMM j).extractLsb' 128 384 := by
  by_cases h : j = i
  · subst h
    simp only [setX, Isakit.update_same]
    bv_decide
  · rw [ZMM_setX_other s v h]

theorem RFLAGS_setX (s : State) (i : BitVec 5) (v : BitVec 128) :
    (setX s i v).RFLAGS = s.RFLAGS := rfl

theorem RFLAGS_next (s : State) (w : BitVec 120) (n : BitVec 64) :
    (next s w n).RFLAGS = s.RFLAGS &&& ~~~0x10000#64 := rfl

theorem run_eq (base : BitVec 64) (s : State) (m : Memory) (h_pc : s.RIP = base)
    (h : Running s) (h_base : base.extractLsb' 0 4 = 0#4)
    (h_mask : User (base - 0x1380#64) 16)
    (h_xi : User (s.GPR 7#5) 16) (h_table : User (s.GPR 6#5) 48)
    (h_sp : User (s.GPR 4#5) 8) (h_ret : User (m.read (s.GPR 4#5) 64) 1)
    (h_sep : 16 ≤ (s.GPR 4#5 - s.GPR 7#5).toNat ∧
      8 ≤ (s.GPR 7#5 - s.GPR 4#5).toNat)
    (h_bytes : m.read (base - 0x1380#64) 128 =
      0x000102030405060708090a0b0c0d0e0f#128) :
    let r := run base program.length s m
    r.outcome = .Retired ∧ r.state.RIP = m.read (s.GPR 4#5) 64 ∧
    r.state.GPR = Isakit.update s.GPR 4#5 (s.GPR 4#5 + 8#64) ∧
    r.env = m.write (s.GPR 7#5) 128
      (bswap (core (bswap (m.read (s.GPR 7#5) 128)) (m.read (s.GPR 6#5) 128)
        (lo (m.read (s.GPR 6#5 + 32#64) 128)))) ∧
    r.state.RFLAGS = s.RFLAGS &&& ~~~0x10000#64 ∧
    (∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] → r.state.ZMM i = s.ZMM i) ∧
    ∀ i, (r.state.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384 := by
  have h_align : (base - 0x1380#64).extractLsb' 0 4 = 0#4 := by bv_decide
  have h_t0 : User (s.GPR 6#5) 16 := h_table.prefix 16 (by decide)
  have h_t2 : User (s.GPR 6#5 + 32#64) 16 := h_table.part 32#64 16 (by decide)
  have h_read : ∀ v : BitVec 128, (m.write (s.GPR 7#5) 128 v).read (s.GPR 4#5) 64 =
      m.read (s.GPR 4#5) 64 := fun v =>
    Memory.read_write_of_disjoint m v h_sep.1 h_sep.2
  subst h_pc
  simp only [run, stepi, stepAdvance, isakit_exec, X_setX_other,
    h, h_align, h_mask, h_xi, h_t0, h_t2, h_sp, h_ret, h_read, h_bytes,
    shuffle_reverse, true_and, ne_eq, BitVec.reduceEq, not_false_eq_true]
  refine ⟨rfl, ?_, fun i hi => ?_, fun i => ?_⟩
  · simp only [RFLAGS_next, RFLAGS_setX, BitVec.and_assoc, BitVec.and_self]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp only [ZMM_next, ZMM_setX_other, hi, ne_eq, not_false_eq_true]
  · simp only [ZMM_next, upper_setX]

end AwsLc.GcmGmultClmul
