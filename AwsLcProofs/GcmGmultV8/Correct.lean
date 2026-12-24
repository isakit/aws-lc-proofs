import AwsLcProofs.GcmGmultV8.Algebra

/-!
`gcm_gmult_v8` multiplies the block at `x0` by the hash key in GF(2^128), as
GHASH of NIST SP 800-38D does, when `x1` holds the table that `gcm_init_v8`
computes from the hash key.
-/

namespace AwsLc.GcmGmultV8

open Model GHASH Isakit

theorem impl_lo (xi h0 h1 : BitVec 128) :
    impl xi h0 (0#64 ++ lo h1) = impl xi h0 h1 := by
  simp only [impl, lo_append]

/-- From an entry at `base` with a return address below 2^55, so that its top
nine bits are clear, `gcm_gmult_v8` returns with the product of the block at
`x0` and the hash key `H` in place of the block, where the first quadword of the
table at `x1` is the twisted hash key with its doublewords swapped and the low
doubleword of the second is the sum of the doublewords of the twisted key. It
writes no other memory, and no general-purpose register or vector register other
than V0 to V3 and V17 to V21. It accesses only the block and the first 32 bytes of
the table. -/
theorem gcm_gmult_v8_correct (base : BitVec 64) (s : State) (e : MemEnv)
    (H : BitVec 128) (h_pc : s.PC = base)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9) (h_safe : e.safe)
    (h_read_block : Covers e.readable (s.R 0#5) 16)
    (h_read_table : Covers e.readable (s.R 1#5) 32)
    (h_write_block : Covers e.writable (s.R 0#5) 16)
    (h_table0 : e.mem.read (s.R 1#5) 128 = swap (twist H))
    (h_table1 : lo (e.mem.read (s.R 1#5 + 16#64) 128) =
      hi (twist H) ^^^ lo (twist H)) :
    let r := run base program.length s e
    r.outcome = .Retired ∧ r.state.PC = s.R 30#5 ∧ r.state.R = s.R ∧
    bswap (r.env.mem.read (s.R 0#5) 128) =
      mul (bswap (e.mem.read (s.R 0#5) 128)) H ∧
    (∀ a, 16#64 ≤ a - s.R 0#5 → r.env.mem a = e.mem a) ∧ r.env.safe ∧
    ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 17#5, 18#5, 19#5, 20#5, 21#5] →
      r.state.Z i = s.Z i := by
  obtain ⟨h_out, h_ret, h_r, h_val, h_mem, h_z⟩ :=
    run_eq base s e h_pc h_lr h_safe h_read_block h_read_table h_write_block
  refine ⟨h_out, h_ret, h_r, ?_, h_mem, h_z⟩
  rw [h_val, ← impl_lo, h_table0, h_table1, ← F_eq_mul]
  simp only [F, bswap_bswap]

end AwsLc.GcmGmultV8
