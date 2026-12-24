import AwsLcProofs.GcmGmultClmul.Algebra

/-!
`gcm_gmult_clmul` multiplies the block at `rdi` by the hash key in GF(2^128), as
GHASH of NIST SP 800-38D does, when `rsi` holds the table that `gcm_init_clmul`
computes from the hash key.
-/

namespace AwsLc.GcmGmultClmul

open Model GHASH Isakit

/-- From an entry at an aligned `base`, `gcm_gmult_clmul` returns to the address
at `rsp` with the product of the block at `rdi` and the hash key `H` in place of
the block, where the first quadword of the table at `rsi` is the twisted hash
key and the doubleword at offset 32 is the sum of the doublewords of the twisted
key. It writes no other memory, no general-purpose register other than `rsp`,
which it advances past the return address, no flag other than the resume flag,
which it clears, and no vector register other than XMM0 to XMM5, whose registers
keep their bits above the low 128.

The program is the function in the object of its assembly file that
`tools/gen.sh` links alone. The quadword 0x1380 bytes before the function, where
that link places the constant of the function, holds the indices of the bytes in
reverse order. The distance is part of an instruction and depends on the link.

The processor is between two instructions with the trap and alignment check
flags clear. The memory that the function accesses and the return address are
user addresses, and the block does not overlap the return address. The function
accesses only the constant, the block, the first 48 bytes of the table, and the
return address. -/
theorem gcm_gmult_clmul_correct (base : BitVec 64) (s : State) (e : MemEnv)
    (H : BitVec 128) (h_pc : s.RIP = base) (h_running : Running s)
    (h_base : base.extractLsb' 0 4 = 0#4)
    (h_const : e.mem.read (base - 0x1380#64) 128 =
      0x000102030405060708090a0b0c0d0e0f#128)
    (h_user_const : User (base - 0x1380#64) 16)
    (h_user_block : User (s.GPR 7#5) 16)
    (h_user_table : User (s.GPR 6#5) 48)
    (h_user_stack : User (s.GPR 4#5) 8)
    (h_user_ret : User (e.mem.read (s.GPR 4#5) 64) 1)
    (h_disjoint : 16 ≤ (s.GPR 4#5 - s.GPR 7#5).toNat ∧
      8 ≤ (s.GPR 7#5 - s.GPR 4#5).toNat)
    (h_safe : e.safe) (h_read_const : Covers e.readable (base - 0x1380#64) 16)
    (h_read_block : Covers e.readable (s.GPR 7#5) 16)
    (h_read_table : Covers e.readable (s.GPR 6#5) 48)
    (h_read_stack : Covers e.readable (s.GPR 4#5) 8)
    (h_write_block : Covers e.writable (s.GPR 7#5) 16)
    (h_table0 : e.mem.read (s.GPR 6#5) 128 = twist H)
    (h_table2 : e.mem.read (s.GPR 6#5 + 32#64) 64 = hi (twist H) ^^^ lo (twist H)) :
    let r := run base program.length s e
    r.outcome = .Retired ∧ r.state.RIP = e.mem.read (s.GPR 4#5) 64 ∧
    r.state.GPR = Isakit.update s.GPR 4#5 (s.GPR 4#5 + 8#64) ∧
    bswap (r.env.mem.read (s.GPR 7#5) 128) =
      mul (bswap (e.mem.read (s.GPR 7#5) 128)) H ∧
    (∀ a, 16#64 ≤ a - s.GPR 7#5 → r.env.mem a = e.mem a) ∧ r.env.safe ∧
    r.state.RFLAGS = s.RFLAGS &&& ~~~0x10000#64 ∧
    (∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] → r.state.ZMM i = s.ZMM i) ∧
    ∀ i, (r.state.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384 := by
  obtain ⟨h_out, h_ret, h_gpr, h_env, h_rest⟩ :=
    run_eq base s e h_pc h_running h_base h_user_const h_user_block h_user_table
      h_user_stack h_user_ret h_disjoint h_const h_read_const h_read_block
      h_read_table h_read_stack h_write_block
  have h_lo : lo (e.mem.read (s.GPR 6#5 + 32#64) 128) = kar (twist H) := by
    rw [show e.mem.read (s.GPR 6#5 + 32#64) 128 =
        e.mem.read (s.GPR 6#5 + 32#64 + 8#64) 64 ++ e.mem.read (s.GPR 6#5 + 32#64) 64 from
      Memory.read_append e.mem _ 64 64 (by decide), lo_append, h_table2, kar]
  refine ⟨h_out, h_ret, h_gpr, ?_, fun a h => ?_, by rw [h_env]; exact h_safe, h_rest⟩
  · rw [h_env, Memory.read_write_same _ _ _ _ (by decide) (by decide),
      bswap_bswap, h_table0, h_lo]
    exact F_eq_mul _ H
  · rw [h_env]
    exact Memory.write_apply_of_le (by bv_omega)

end AwsLc.GcmGmultClmul
