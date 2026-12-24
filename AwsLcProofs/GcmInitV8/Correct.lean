import AwsLcProofs.GcmInitV8.Algebra
import AwsLcProofs.GcmGmultV8.Correct

/-!
`gcm_init_v8` computes the table of GHASH for a hash key, and
`gcm_gmult_v8` with that table multiplies by the hash key.
-/

namespace AwsLc.GcmInitV8

open Model GHASH Isakit

/-- From an entry at `base` with a return address below 2^55, so that its top
nine bits are clear, where the quadword at `x1` is the hash key `H` with its
doublewords swapped, as AWS-LC passes it in two doublewords from the most
significant, `gcm_init_v8` returns with `x0` advanced by 144 and the table of
`H` in the twelve quadwords at `x0`. It writes no other memory, no other
general-purpose register, and no vector register from V8 to V15, and accesses
only those quadwords. -/
theorem gcm_init_v8_correct (base : BitVec 64) (s : State) (e : MemEnv)
    (H : BitVec 128) (h_pc : s.PC = base)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9) (h_safe : e.safe)
    (h_read_key : Covers e.readable (s.R 1#5) 16)
    (h_write_table : Covers e.writable (s.R 0#5) 192)
    (h_H : e.mem.read (s.R 1#5) 128 = swap H) :
    let r := run base program.length s e
    r.outcome = .Retired ∧ r.state.PC = s.R 30#5 ∧
    r.state.R = Isakit.update s.R 0#5 (s.R 0#5 + 144#64) ∧
    readTable r.env.mem (s.R 0#5) 12 = htable H ∧
    (∀ a, 192 ≤ (a - s.R 0#5).toNat → r.env.mem a = e.mem a) ∧ r.env.safe ∧
    ∀ i ∈ [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5],
      r.state.Z i = s.Z i := by
  obtain ⟨h_out, h_ret, h_r, h_table, h_mem, h_z⟩ :=
    run_eq base s e h_pc h_lr h_safe h_read_key h_write_table
  refine ⟨h_out, h_ret, h_r, ?_, h_mem, h_z⟩
  rw [h_table, h_H, values_eq]

/-- With the table of the hash key `H` at `x1`, as `gcm_init_v8` stores it,
`gcm_gmult_v8` returns with the product of the block at `x0` and `H` in place
of the block. -/
theorem gcm_gmult_v8_of_table (base : BitVec 64) (s : GcmGmultV8.Model.State)
    (e : MemEnv) (H : BitVec 128) (h_pc : s.PC = base)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9) (h_safe : e.safe)
    (h_read_block : Covers e.readable (s.R 0#5) 16)
    (h_read_table : Covers e.readable (s.R 1#5) 32)
    (h_write_block : Covers e.writable (s.R 0#5) 16)
    (h_table : readTable e.mem (s.R 1#5) 12 = htable H) :
    let r := GcmGmultV8.Model.run base GcmGmultV8.Model.program.length s e
    bswap (r.env.mem.read (s.R 0#5) 128) =
      mul (bswap (e.mem.read (s.R 0#5) 128)) H := by
  simp only [readTable, htable, powers, List.map, List.cons.injEq] at h_table
  obtain ⟨h0, h1, -⟩ := h_table
  have h_table1 : lo (e.mem.read (s.R 1#5 + 16#64) 128) =
      hi (twist H) ^^^ lo (twist H) := by
    rw [h1, lo_append, kar]
  exact (GcmGmultV8.gcm_gmult_v8_correct base s e H h_pc h_lr h_safe h_read_block
    h_read_table h_write_block h0 h_table1).2.2.2.1

end AwsLc.GcmInitV8
