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

theorem run_eq (base : BitVec 64) (s : State) (e : MemEnv) (h_pc : s.RIP = base)
    (h : Running s) (h_base : base.extractLsb' 0 4 = 0#4)
    (h_mask : User (base - 0x1380#64) 16)
    (h_xi : User (s.GPR 7#5) 16) (h_table : User (s.GPR 6#5) 48)
    (h_sp : User (s.GPR 4#5) 8) (h_ret : User (e.mem.read (s.GPR 4#5) 64) 1)
    (h_sep : 16 ≤ (s.GPR 4#5 - s.GPR 7#5).toNat ∧
      8 ≤ (s.GPR 7#5 - s.GPR 4#5).toNat)
    (h_bytes : e.mem.read (base - 0x1380#64) 128 =
      0x000102030405060708090a0b0c0d0e0f#128)
    (h_read_mask : Covers e.readable (base - 0x1380#64) 16)
    (h_read_xi : Covers e.readable (s.GPR 7#5) 16)
    (h_read_table : Covers e.readable (s.GPR 6#5) 48)
    (h_read_sp : Covers e.readable (s.GPR 4#5) 8)
    (h_write_xi : Covers e.writable (s.GPR 7#5) 16) :
    let r := run base program.length s e
    r.outcome = .Retired ∧ r.state.RIP = e.mem.read (s.GPR 4#5) 64 ∧
    r.state.GPR = Isakit.update s.GPR 4#5 (s.GPR 4#5 + 8#64) ∧
    r.env = { e with
      mem := e.mem.write (s.GPR 7#5) 128
        (bswap (core (bswap (e.mem.read (s.GPR 7#5) 128))
          (e.mem.read (s.GPR 6#5) 128)
          (lo (e.mem.read (s.GPR 6#5 + 32#64) 128)))) } ∧
    r.state.RFLAGS = s.RFLAGS &&& ~~~0x10000#64 ∧
    (∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] → r.state.ZMM i = s.ZMM i) ∧
    ∀ i, (r.state.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384 := by
  have h_align : (base - 0x1380#64).extractLsb' 0 4 = 0#4 := by bv_decide
  have h_t0 : User (s.GPR 6#5) 16 := h_table.prefix 16 (by decide)
  have h_t2 : User (s.GPR 6#5 + 32#64) 16 := h_table.part 32#64 16 (by decide)
  have h_read : ∀ v : BitVec 128, (e.mem.write (s.GPR 7#5) 128 v).read (s.GPR 4#5) 64 =
      e.mem.read (s.GPR 4#5) 64 := fun v =>
    Memory.read_write_of_disjoint e.mem v h_sep.1 h_sep.2
  have h_c0 : Covers e.readable (s.GPR 6#5) 16 := h_read_table.part (by bv_omega)
  have h_c2 : Covers e.readable (s.GPR 6#5 + 32#64) 16 :=
    h_read_table.part (by bv_omega)
  subst h_pc
  simp only [run, stepi, stepAdvance, isakit_exec, X_setX_other,
    h, h_align, h_mask, h_xi, h_t0, h_t2, h_sp, h_ret, h_read, h_bytes,
    MemEnv.loaded_of_covers, MemEnv.stored_of_covers, h_read_mask, h_read_xi,
    h_c0, h_c2, h_read_sp, h_write_xi, shuffle_reverse, true_and, ne_eq, BitVec.reduceEq, not_false_eq_true]
  refine ⟨rfl, ?_, fun i hi => ?_, fun i => ?_⟩
  · simp only [RFLAGS_next, RFLAGS_setX, BitVec.and_assoc, BitVec.and_self]
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp only [ZMM_next, ZMM_setX_other, hi, ne_eq, not_false_eq_true]
  · simp only [ZMM_next, upper_setX]

end AwsLc.GcmGmultClmul
