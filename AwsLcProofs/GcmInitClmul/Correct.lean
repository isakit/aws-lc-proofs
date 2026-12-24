import AwsLcProofs.GcmInitClmul.Algebra
import AwsLcProofs.GcmGmultClmul.Correct

/-!
`gcm_init_clmul` computes the table of GHASH for a hash key, and
`gcm_gmult_clmul` with that table multiplies by the hash key.
-/

namespace AwsLc.GcmInitClmul

open Model GHASH Isakit

theorem add_sub_add (x c d : BitVec 64) : x + d - (x + c) = d - c := by
  bv_decide

theorem read_write_add (m : Memory) (x c d : BitVec 64) (v : BitVec 128)
    (h : 16 ≤ (d - c).toNat ∧ 16 ≤ (c - d).toNat) :
    (m.write (x + c) 128 v).read (x + d) 128 = m.read (x + d) 128 := by
  apply Memory.read_write_of_disjoint <;> rw [add_sub_add]
  · exact h.1
  · exact h.2

/-- The six quadwords that `store` writes read back. -/
theorem readTable_store (m : Memory) (a : BitVec 64) (v0 v1 v2 v3 v4 v5 : BitVec 128) :
    readTable (store m a [v0, v1, v2, v3, v4, v5]) a 6 =
      [v0, v1, v2, v3, v4, v5] := by
  have same : ∀ (m : Memory) (a : BitVec 64) (v : BitVec 128),
      (m.write a 128 v).read a 128 = v :=
    fun m a v => Memory.read_write_same m a 128 v (by decide) (by decide)
  rw [← BitVec.add_zero a]
  simp only [readTable, store, BitVec.add_assoc, BitVec.reduceAdd]
  simp (disch := decide) only [read_write_add, same]

theorem store_apply (m : Memory) (a x : BitVec 64) (l : List (BitVec 128))
    (h : 96#64 ≤ x - a) : store m a l x = m x := by
  unfold store
  split
  · simp (disch := bv_omega) only [Memory.write_apply_of_le]
  · rfl

/-- From an entry at an aligned `base`, where the quadword at `rsi` is the hash
key `H` with its doublewords swapped, as AWS-LC passes it in two doublewords from
the most significant, `gcm_init_clmul` returns to the address at `rsp` with the
table of `H` in the six quadwords at `rdi`. It writes no other memory, no
general-purpose register other than `rsp`, which it advances past the return
address, no flag other than the resume flag, which it clears, and no vector
register other than XMM0 to XMM6, whose registers keep their bits above the low
128.

The program is the function in the object of its assembly file that
`tools/gen.sh` links alone. The quadword 0x1110 bytes before the function, where
that link places the constant of the function, holds the constant of the
reduction. The distance is part of an instruction and depends on the link.

The processor is between two instructions with the trap and alignment check
flags clear. The memory that the function accesses and the return address are
user addresses, and the table does not overlap the return address. The function
accesses only the constant, the hash key, the table, and the return address. -/
theorem gcm_init_clmul_correct (base : BitVec 64) (s : State) (e : MemEnv)
    (H : BitVec 128) (h_pc : s.RIP = base) (h_running : Running s)
    (h_base : base.extractLsb' 0 4 = 0#4)
    (h_const : e.mem.read (base - 0x1110#64) 128 =
      0xc2000000000000000000000000000001#128)
    (h_user_const : User (base - 0x1110#64) 16)
    (h_user_key : User (s.GPR 6#5) 16)
    (h_user_table : User (s.GPR 7#5) 96)
    (h_user_stack : User (s.GPR 4#5) 8)
    (h_user_ret : User (e.mem.read (s.GPR 4#5) 64) 1)
    (h_disjoint : 96 ≤ (s.GPR 4#5 - s.GPR 7#5).toNat ∧
      8 ≤ (s.GPR 7#5 - s.GPR 4#5).toNat)
    (h_safe : e.safe) (h_read_const : Covers e.readable (base - 0x1110#64) 16)
    (h_read_key : Covers e.readable (s.GPR 6#5) 16)
    (h_read_stack : Covers e.readable (s.GPR 4#5) 8)
    (h_write_table : Covers e.writable (s.GPR 7#5) 96)
    (h_H : e.mem.read (s.GPR 6#5) 128 = swap H) :
    let r := run base program.length s e
    r.outcome = .Retired ∧ r.state.RIP = e.mem.read (s.GPR 4#5) 64 ∧
    r.state.GPR = Isakit.update s.GPR 4#5 (s.GPR 4#5 + 8#64) ∧
    readTable r.env.mem (s.GPR 7#5) 6 = clmulTable H ∧
    (∀ a, 96#64 ≤ a - s.GPR 7#5 → r.env.mem a = e.mem a) ∧ r.env.safe ∧
    r.state.RFLAGS = s.RFLAGS &&& ~~~0x10000#64 ∧
    (∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5] → r.state.ZMM i = s.ZMM i) ∧
    ∀ i, (r.state.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384 := by
  obtain ⟨h_out, h_ret, h_gpr, h_env, h_rest⟩ :=
    run_eq base s e _ h_pc h_running h_base h_user_const h_user_key h_user_table
      h_user_stack h_user_ret h_disjoint h_const h_read_const h_read_key
      h_read_stack h_write_table
  refine ⟨h_out, h_ret, h_gpr, ?_, fun a h => ?_, by rw [h_env]; exact h_safe, h_rest⟩
  · rw [h_env, h_H, twistImpl_eq, values, readTable_store, ← values_eq, values]
  · simp only [h_env, store_apply _ _ _ _ h]

/-- With the table of the hash key `H` at `rsi`, as `gcm_init_clmul` stores it,
`gcm_gmult_clmul` returns with the product of the block at `rdi` and `H` in place
of the block. The other hypotheses are those of `gcm_gmult_clmul_correct`. -/
theorem gcm_gmult_clmul_of_table (base : BitVec 64)
    (s : GcmGmultClmul.Model.State) (e : MemEnv) (H : BitVec 128)
    (h_pc : s.RIP = base) (h_running : GcmGmultClmul.Running s)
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
    (h_table : readTable e.mem (s.GPR 6#5) 6 = clmulTable H) :
    let r := GcmGmultClmul.Model.run base GcmGmultClmul.Model.program.length s e
    bswap (r.env.mem.read (s.GPR 7#5) 128) =
      mul (bswap (e.mem.read (s.GPR 7#5) 128)) H := by
  simp only [readTable, clmulTable, powers, List.map, List.cons.injEq,
    BitVec.add_assoc, BitVec.reduceAdd] at h_table
  obtain ⟨h0, -, h2, -⟩ := h_table
  have h_lo : e.mem.read (s.GPR 6#5 + 32#64) 64 = hi (twist H) ^^^ lo (twist H) := by
    rw [← kar, ← lo_append (kar (twist (mul H H))) (kar (twist H)), ← h2,
      show e.mem.read (s.GPR 6#5 + 32#64) 128 =
        e.mem.read (s.GPR 6#5 + 32#64 + 8#64) 64 ++ e.mem.read (s.GPR 6#5 + 32#64) 64 from
      Memory.read_append e.mem _ 64 64 (by decide), lo_append]
  exact (GcmGmultClmul.gcm_gmult_clmul_correct base s e H h_pc h_running h_base
    h_const h_user_const h_user_block h_user_table h_user_stack h_user_ret
    h_disjoint h_safe h_read_const h_read_block h_read_table h_read_stack
    h_write_block h0 h_lo).2.2.2.1

end AwsLc.GcmInitClmul
