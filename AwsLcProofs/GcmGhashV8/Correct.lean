import AwsLcProofs.GcmGhashV8.Algebra
import AwsLcProofs.Specs.HTable

/-!
`gcm_ghash_v8` updates the hash at `x0` with GHASH of NIST SP 800-38D of the
blocks at `x2`, when `x1` holds the table that `gcm_init_v8` computes from the
hash key. The segments of its execution compose into a run for each length.
-/

namespace AwsLc.GcmGhashV8

open Model GHASH Isakit

theorem run_seq {base : BitVec 64} {n k : Nat} {s s' : State} {e e' : MemEnv}
    (h : run base n s e = ⟨.Retired, s', e'⟩) :
    run base (n + k) s e = run base k s' e' := by
  rw [run_add, h]

theorem V_eq {s s' : State} {i : BitVec 5} (h : s'.Z i = s.Z i) : V s' i = V s i := by
  simp only [V, h]

/-- The first six quadwords of the table of `gcm_init_v8`. -/
theorem table_eq {m : Memory} {a : BitVec 64} {H : BitVec 128}
    (h : readTable m a 12 = htable H) :
    m.read a 128 = swap (twist H) ∧
    m.read (a + 16#64) 128 = kar (twist (P2 H)) ++ kar (twist H) ∧
    m.read (a + 32#64) 128 = swap (twist (P2 H)) ∧
    m.read (a + 48#64) 128 = swap (twist (P3 H)) ∧
    m.read (a + 64#64) 128 = kar (twist (P4 H)) ++ kar (twist (P3 H)) ∧
    m.read (a + 80#64) 128 = swap (twist (P4 H)) := by
  simp only [readTable, htable, powers, List.map, List.cons.injEq, BitVec.add_assoc,
    BitVec.reduceAdd] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := h
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- Proves that a register outside one list of registers is outside another. -/
macro "mem_tac" : tactic => `(tactic| (
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at * <;> bv_omega))

/-- The memory that `gcm_ghash_v8` may access for `n` blocks: the hash, the first
six quadwords of the table, and the blocks. -/
structure Access (s : State) (e : MemEnv) (n : Nat) : Prop where
  hash : Covers e.readable (s.R 0#5) 16
  table : Covers e.readable (s.R 1#5) 96
  blocks : Covers e.readable (s.R 2#5) (16 * n)
  out : Covers e.writable (s.R 0#5) 16

/-- The statement about a run of `gcm_ghash_v8` from `s` on `n` blocks: it
returns with GHASH of the blocks at `x2` from the hash at `x0` in place of the
hash, writes no other memory, no general-purpose register other than `x1`, `x2`,
`x3`, and `x12`, and no vector register from V8 to V15, and its accesses are
safe. -/
def Spec (s : State) (e : MemEnv) (H : BitVec 128) (n : Nat) (r : Result MemEnv) :
    Prop :=
  r.outcome = .Retired ∧ r.state.PC = s.R 30#5 ∧
  (∀ i, i ∉ [1#5, 2#5, 3#5, 12#5] → r.state.R i = s.R i) ∧
  bswap (r.env.mem.read (s.R 0#5) 128) =
    ghash H (bswap (e.mem.read (s.R 0#5) 128)) (blocks e.mem (s.R 2#5) n) ∧
  (∀ a, 16#64 ≤ a - s.R 0#5 → r.env.mem a = e.mem a) ∧ (e.safe → r.env.safe) ∧
  ∀ i ∈ [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5], r.state.Z i = s.Z i

theorem spec_one (base : BitVec 64) (s : State) (e : MemEnv) (H : BitVec 128)
    (h_pc : s.PC = base) (h_base : base < 0x7fffffffff0000#64)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_table : readTable e.mem (s.R 1#5) 12 = htable H) (h_len : s.R 3#5 = 16#64)
    (ha : Access s e 1) :
    Spec s e H 1 (run base 41 s e) := by
  obtain ⟨t0, t1, -, -, -, -⟩ := table_eq h_table
  obtain ⟨s1, e1, h1, he1, hpc1, -, -, -, hv0, hv3, hv16, hv19, hv20, hv21, -, hR1, hZ1⟩ :=
    entry_run base s e h_pc h_base (by rw [h_len]; rfl) ha.hash ha.table
      (ha.blocks.part (by bv_omega))
  rw [he1] at h1
  rw [h_len] at hpc1
  obtain ⟨s2, e2, h2, hpc2, hst, hmem, hsafe, hR2, hZ2⟩ :=
    tail_run base s1 e hpc1 (by rw [hR1 _ (by decide)]; exact h_lr)
      (by rw [hR1 _ (by decide)]; exact ha.out)
  have hx0 := hR1 0#5 (by decide)
  rw [Spec, show 41 = 18 + 23 from rfl, run_seq h1, h2]
  refine ⟨rfl, ?_, fun i hi => ?_, ?_, fun a h => ?_, hsafe, fun i hi => ?_⟩
  · rw [hpc2, hR1 _ (by decide)]
  · rw [hR2, hR1 i (by mem_tac)]
  · rw [hx0] at hst
    rw [hst, hv0, hv3, hv16, hv19, hv20, hv21, t0, t1]
    simp only [swap_rev64, rev64_swap, bswap_bswap, swap_swap]
    simp only [rev64_eq, tail_eq, blocks, readTable, List.map]
  · exact hmem a (by rwa [hx0])
  · rw [hZ2 i (by mem_tac), hZ1 i (by mem_tac)]

theorem spec_two (base : BitVec 64) (s : State) (e : MemEnv) (H : BitVec 128)
    (h_pc : s.PC = base) (h_base : base < 0x7fffffffff0000#64)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_table : readTable e.mem (s.R 1#5) 12 = htable H) (h_len : s.R 3#5 = 32#64)
    (ha : Access s e 2) :
    Spec s e H 2 (run base 70 s e) := by
  obtain ⟨t0, t1, t2, -, -, -⟩ := table_eq h_table
  obtain ⟨s1, e1, h1, he1, hpc1, hx2, hx3, hx12, hv0, hv3, -, hv19, hv20, hv21, hv22,
    hR1, hZ1⟩ := entry_run base s e h_pc h_base (by rw [h_len]; rfl) ha.hash ha.table
      (ha.blocks.part (by bv_omega))
  rw [he1] at h1
  rw [h_len] at hpc1 hx3 hx12
  replace hx12 : s1.R 12#5 = 0#64 := by rw [hx12]; rfl
  obtain ⟨s2, e2, h2, he2, hpc2, hw0, -, -, hR2, hZ2⟩ :=
    pair_run base s1 e hpc1 h_base (by rw [hx3]; rfl)
      (by rw [hx2]; exact ha.blocks.part (by bv_omega))
      (by rw [hx2, hx12]; exact ha.blocks.part (by bv_omega))
  rw [he2] at h2
  rw [hx3] at hpc2
  have hlr : (s2.R 30#5).extractLsb' 55 9 = 0#9 := by
    rw [hR2 _ (by decide), hR1 _ (by decide)]; exact h_lr
  obtain ⟨s3, e3, h3, hpc3, hst, hmem, hsafe, hR3, hZ3⟩ :=
    store_run base s2 e hpc2 hlr (by rw [hR2 _ (by decide), hR1 _ (by decide)]; exact ha.out)
  have hx0 : s2.R 0#5 = s.R 0#5 := by rw [hR2 _ (by decide), hR1 _ (by decide)]
  rw [Spec, show 70 = 18 + (48 + 4) from rfl, run_seq h1, run_seq h2, h3]
  refine ⟨rfl, ?_, fun i hi => ?_, ?_, fun a h => ?_, hsafe, fun i hi => ?_⟩
  · rw [hpc3, hR2 _ (by decide), hR1 _ (by decide)]
  · rw [hR3, hR2 i (by mem_tac), hR1 i (by mem_tac)]
  · rw [hx0] at hst
    rw [hst, hw0, hv0, hv3, hv19, hv20, hv21, hv22, hx2, t0, t1, t2]
    simp only [swap_rev64, rev64_swap, bswap_bswap, swap_swap]
    simp only [rev64_eq, pair_eq, blocks, readTable, List.map]
  · exact hmem a (by rwa [hx0])
  · rw [hZ3 i (by mem_tac), hZ2 i (by mem_tac), hZ1 i (by mem_tac)]

theorem spec_three (base : BitVec 64) (s : State) (e : MemEnv) (H : BitVec 128)
    (h_pc : s.PC = base) (h_base : base < 0x7fffffffff0000#64)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_table : readTable e.mem (s.R 1#5) 12 = htable H) (h_len : s.R 3#5 = 48#64)
    (ha : Access s e 3) :
    Spec s e H 3 (run base 89 s e) := by
  obtain ⟨t0, t1, t2, -, -, -⟩ := table_eq h_table
  obtain ⟨s1, e1, h1, he1, hpc1, hx2, hx3, hx12, hv0, hv3, -, hv19, hv20, hv21, hv22,
    hR1, hZ1⟩ := entry_run base s e h_pc h_base (by rw [h_len]; rfl) ha.hash ha.table
      (ha.blocks.part (by bv_omega))
  rw [he1] at h1
  rw [h_len] at hpc1 hx3 hx12
  replace hx12 : s1.R 12#5 = 16#64 := by rw [hx12]; rfl
  obtain ⟨s2, e2, h2, he2, hpc2, hw0, hw3, hw16, hR2, hZ2⟩ :=
    pair_run base s1 e hpc1 h_base (by rw [hx3]; rfl)
      (by rw [hx2]; exact ha.blocks.part (by bv_omega))
      (by rw [hx2, hx12]; exact ha.blocks.part (by bv_omega))
  rw [he2] at h2
  rw [hx3] at hpc2
  have hlr : (s2.R 30#5).extractLsb' 55 9 = 0#9 := by
    rw [hR2 _ (by decide), hR1 _ (by decide)]; exact h_lr
  obtain ⟨s3, e3, h3, hpc3, hst, hmem, hsafe, hR3, hZ3⟩ :=
    tail_run base s2 e hpc2 hlr (by rw [hR2 _ (by decide), hR1 _ (by decide)]; exact ha.out)
  have hx0 : s2.R 0#5 = s.R 0#5 := by rw [hR2 _ (by decide), hR1 _ (by decide)]
  rw [Spec, show 89 = 18 + (48 + 23) from rfl, run_seq h1, run_seq h2, h3]
  refine ⟨rfl, ?_, fun i hi => ?_, ?_, fun a h => ?_, hsafe, fun i hi => ?_⟩
  · rw [hpc3, hR2 _ (by decide), hR1 _ (by decide)]
  · rw [hR3, hR2 i (by mem_tac), hR1 i (by mem_tac)]
  · rw [hx0] at hst
    rw [hst, hw0, hw3, hw16, V_eq (hZ2 19#5 (by decide)), V_eq (hZ2 20#5 (by decide)),
      V_eq (hZ2 21#5 (by decide)), hv0, hv3, hv19, hv20, hv21, hv22, hx2, hx12, t0,
      t1, t2]
    simp only [swap_rev64, rev64_swap, bswap_bswap, swap_swap]
    simp only [rev64_eq, pair_eq, tail_eq, ← ghash_append, blocks, readTable,
      List.map, BitVec.add_assoc, BitVec.reduceAdd, List.cons_append, List.nil_append]
  · exact hmem a (by rwa [hx0])
  · rw [hZ3 i (by mem_tac), hZ2 i (by mem_tac), hZ1 i (by mem_tac)]

/-! The paths of 64 bytes or more, through `gcm_ghash_v8_4x`. -/

theorem subC_eq (a b : BitVec 64) : subC a b = decide (b.toNat ≤ a.toNat) := rfl

/-- The quadwords of the table in the vector registers of `gcm_ghash_v8_4x`
and the constant of the reduction. -/
def Tab (s : State) (H : BitVec 128) : Prop :=
  V s 19#5 = C0 ∧ V s 20#5 = twist H ∧ V s 21#5 = kar (twist (P2 H)) ++ kar (twist H) ∧
  V s 22#5 = twist (P2 H) ∧ V s 26#5 = twist (P3 H) ∧
  V s 27#5 = kar (twist (P4 H)) ++ kar (twist (P3 H)) ∧ V s 28#5 = twist (P4 H)

theorem Tab.frame {s s' : State} {H : BitVec 128} (h : Tab s H)
    (hz : ∀ i ∈ [19#5, 20#5, 21#5, 22#5, 26#5, 27#5, 28#5], s'.Z i = s.Z i) :
    Tab s' H := by
  obtain ⟨h19, h20, h21, h22, h26, h27, h28⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq] at hz
  obtain ⟨z19, z20, z21, z22, z26, z27, z28⟩ := hz
  exact ⟨by rw [V_eq z19, h19], by rw [V_eq z20, h20], by rw [V_eq z21, h21],
    by rw [V_eq z22, h22], by rw [V_eq z26, h26], by rw [V_eq z27, h27],
    by rw [V_eq z28, h28]⟩

/-- The state of `gcm_ghash_v8_4x` at the head of its loop for the hash `Y`
of the blocks before `q`, the four blocks at `q`, and `x2` at the next four
blocks: `v0` holds the hash, `v4` the first block, and `v29`, `v31`, and
`v30` the unreduced products of the other three. -/
def Cur (s : State) (m : Memory) (H Y : BitVec 128) (q : BitVec 64) : Prop :=
  s.R 2#5 = q + 64#64 ∧ V s 0#5 = swap Y ∧ V s 4#5 = rev64 (m.read q 128) ∧
  V s 29#5 = accLo (rev64 (m.read (q + 16#64) 128)) (rev64 (m.read (q + 32#64) 128))
    (rev64 (m.read (q + 48#64) 128)) (twist H) (twist (P2 H)) (twist (P3 H)) ∧
  V s 31#5 = accHi (rev64 (m.read (q + 16#64) 128)) (rev64 (m.read (q + 32#64) 128))
    (rev64 (m.read (q + 48#64) 128)) (twist H) (twist (P2 H)) (twist (P3 H)) ∧
  V s 30#5 = accMid (rev64 (m.read (q + 16#64) 128)) (rev64 (m.read (q + 32#64) 128))
    (rev64 (m.read (q + 48#64) 128)) (kar (twist (P2 H)) ++ kar (twist H))
    (kar (twist (P4 H)) ++ kar (twist (P3 H)))

/-- The reduction of the products of the four blocks of a state at the head
of the loop is the hash after them. -/
theorem group_val {s : State} {m : Memory} {H Y : BitVec 128} {q : BitVec 64}
    (hT : Tab s H) (hC : Cur s m H Y q) :
    red (pL (V s 28#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 29#5)
      (pH (V s 28#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 31#5)
      (pMH (V s 27#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 30#5) (V s 19#5) =
      ghash H Y (blocks m q 4) := by
  obtain ⟨h19, -, -, -, -, h27, h28⟩ := hT
  obtain ⟨-, h0, h4, h29, h31, h30⟩ := hC
  rw [h19, h27, h28, h0, h4, h29, h31, h30]
  simp only [rev64_eq, group_eq, blocks, readTable, List.map, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem iter_spec (base : BitVec 64) (e : MemEnv) (H : BitVec 128)
    (h_base : base < 0x7fffffffff0000#64) (s : State) (Y : BitVec 128) (q : BitVec 64)
    (h_pc : s.PC = base + 0x210#64) (hT : Tab s H) (hC : Cur s e.mem H Y q)
    (ha : Covers e.readable (q + 64#64) 64) :
    ∃ s', run base 50 s e = ⟨.Retired, s', e⟩ ∧
      s'.PC = (if subC (s.R 3#5) 0x40#64 then base + 0x210#64 else base + 0x2d8#64) ∧
      Tab s' H ∧ Cur s' e.mem H (ghash H Y (blocks e.mem q 4)) (q + 64#64) ∧
      s'.R 3#5 = s.R 3#5 - 0x40#64 ∧
      (∀ i, i ∉ [2#5, 3#5] → s'.R i = s.R i) ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 23#5,
        24#5, 25#5, 29#5, 30#5, 31#5] → s'.Z i = s.Z i := by
  obtain ⟨s1, e1, h1, he1, hpc1, hx2, hx3, hv0, hv4, hv29, hv31, hv30, hR1, hZ1⟩ :=
    loop_run base s e h_pc h_base (by rw [hC.1]; exact ha)
  rw [he1] at h1
  have hT1 := hT.frame (fun i hi => hZ1 i (by mem_tac))
  have hg := group_val hT hC
  obtain ⟨-, h20, h21, h22, h26, h27, -⟩ := hT
  obtain ⟨hq, -⟩ := hC
  refine ⟨s1, h1, hpc1, hT1, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hx3, hR1, hZ1⟩
  · rw [hx2, hq]
  · rw [hv0, hg]
  · rw [hv4, hq]
  · rw [hv29, hq, h20, h22, h26]
  · rw [hv31, hq, h20, h22, h26]
  · rw [hv30, hq, h21, h27]

theorem loop_spec (base : BitVec 64) (e : MemEnv) (H : BitVec 128)
    (h_base : base < 0x7fffffffff0000#64) (r : Nat) (hr : r < 4) :
    ∀ (k : Nat) (s : State) (Y : BitVec 128) (q : BitVec 64),
      s.PC = base + 0x210#64 → Tab s H → Cur s e.mem H Y q →
      (s.R 3#5).toNat = 64 * k + 16 * r →
      Covers e.readable (q + 64#64) (64 * (k + 1)) →
      ∃ s', run base (50 * (k + 1)) s e = ⟨.Retired, s', e⟩ ∧
        s'.PC = base + 0x2d8#64 ∧ Tab s' H ∧
        Cur s' e.mem H (ghash H Y (blocks e.mem q (4 * (k + 1))))
          (q + BitVec.ofNat 64 (64 * (k + 1))) ∧
        s'.R 3#5 + 0x40#64 = BitVec.ofNat 64 (16 * r) ∧
        (∀ i, i ∉ [2#5, 3#5] → s'.R i = s.R i) ∧
        ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 23#5,
          24#5, 25#5, 29#5, 30#5, 31#5] → s'.Z i = s.Z i := by
  intro k
  induction k with
  | zero =>
    intro s Y q h_pc hT hC h3 ha
    obtain ⟨s1, h1, hpc1, hT1, hC1, hx3, hR1, hZ1⟩ :=
      iter_spec base e H h_base s Y q h_pc hT hC (ha.part (by bv_omega))
    have hc : subC (s.R 3#5) 0x40#64 = false := by
      simp only [subC_eq, decide_eq_false_iff_not]; bv_omega
    rw [hc] at hpc1
    simp only [Nat.zero_add, Nat.mul_one]
    exact ⟨s1, h1, hpc1, hT1, hC1, by rw [hx3]; bv_omega, hR1, hZ1⟩
  | succ k ih =>
    intro s Y q h_pc hT hC h3 ha
    obtain ⟨s1, h1, hpc1, hT1, hC1, hx3, hR1, hZ1⟩ :=
      iter_spec base e H h_base s Y q h_pc hT hC (ha.part (by bv_omega))
    have hc : subC (s.R 3#5) 0x40#64 = true := by
      simp only [subC_eq, decide_eq_true_eq]; bv_omega
    rw [hc] at hpc1
    obtain ⟨s', h', hpc', hT', hC', hx3', hR', hZ'⟩ :=
      ih s1 _ _ hpc1 hT1 hC1 (by rw [hx3]; bv_omega) (ha.part (by bv_omega))
    have hb : ghash H (ghash H Y (blocks e.mem q 4)) (blocks e.mem (q + 64#64) (4 * (k + 1))) =
        ghash H Y (blocks e.mem q (4 * (k + 1 + 1))) := by
      rw [← ghash_append, show 4 * (k + 1 + 1) = 4 + 4 * (k + 1) by omega, blocks_add]
    have hq : q + 64#64 + BitVec.ofNat 64 (64 * (k + 1)) =
        q + BitVec.ofNat 64 (64 * (k + 1 + 1)) := by
      bv_omega
    rw [hb, hq] at hC'
    refine ⟨s', ?_, hpc', hT', hC', hx3', fun i hi => ?_, fun i hi => ?_⟩
    · rw [show 50 * (k + 1 + 1) = 50 + 50 * (k + 1) by omega, run_seq h1, h']
    · rw [hR' i hi, hR1 i hi]
    · rw [hZ' i hi, hZ1 i hi]

/-- The number of instructions of `gcm_ghash_v8_4x` from the exit of its loop
to its return, for `r` blocks after the last four. -/
def finSteps : Nat → Nat
  | 0 => 27
  | 1 => 50
  | 2 => 61
  | _ => 70

theorem finish_spec (base : BitVec 64) (e : MemEnv) (H : BitVec 128)
    (h_base : base < 0x7fffffffff0000#64) (s : State) (Y : BitVec 128) (q : BitVec 64)
    (r : Nat) (hr : r < 4) (h_pc : s.PC = base + 0x2d8#64)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9) (hT : Tab s H) (hC : Cur s e.mem H Y q)
    (h3 : s.R 3#5 + 0x40#64 = BitVec.ofNat 64 (16 * r))
    (ha : Covers e.readable (q + 64#64) (16 * r))
    (h_out : Covers e.writable (s.R 0#5) 16) :
    ∃ s' e', run base (finSteps r) s e = ⟨.Retired, s', e'⟩ ∧ s'.PC = s.R 30#5 ∧
      bswap (e'.mem.read (s.R 0#5) 128) = ghash H Y (blocks e.mem q (4 + r)) ∧
      (∀ a, 16#64 ≤ a - s.R 0#5 → e'.mem a = e.mem a) ∧ (e.safe → e'.safe) ∧
      (∀ i, i ∉ [3#5] → s'.R i = s.R i) ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 23#5, 24#5,
        29#5, 30#5, 31#5] → s'.Z i = s.Z i := by
  obtain ⟨s1, e1, h1, he1, hpc1, hx3, hv0, hv2, hv1, hR1, hZ1⟩ := exit_run base s e h_pc h_base
  rw [he1] at h1
  have hY : red (V s1 0#5) (V s1 2#5) (V s1 1#5) (V s1 19#5) = ghash H Y (blocks e.mem q 4) := by
    rw [hv0, hv2, hv1, V_eq (hZ1 19#5 (by decide)), group_val hT hC]
  obtain ⟨h19, h20, h21, h22, h26, h27, -⟩ := hT.frame (s' := s1) (fun i hi => hZ1 i (by mem_tac))
  have hq : s1.R 2#5 = q + 64#64 := by rw [hR1 _ (by decide)]; exact hC.1
  have hx0 : s1.R 0#5 = s.R 0#5 := hR1 _ (by decide)
  have hlr : (s1.R 30#5).extractLsb' 55 9 = 0#9 := by rw [hR1 _ (by decide)]; exact h_lr
  have h_out1 : Covers e.writable (s1.R 0#5) 16 := by rw [hx0]; exact h_out
  rw [h3] at hpc1 hx3
  obtain _ | _ | _ | _ | r := r
  · replace hpc1 : s1.PC = base + 0x484#64 := hpc1.trans rfl
    obtain ⟨s2, e2, h2, hpc2, hst, hmem, hsafe, hR2, hZ2⟩ :=
      final_run base s1 e hpc1 hlr h_out1
    rw [hx0] at hst
    refine ⟨s2, e2, ?_, ?_, ?_, fun a h => hmem a (by rwa [hx0]), hsafe,
      fun i hi => ?_,
      fun i hi => ?_⟩
    · rw [show finSteps 0 = 11 + 16 from rfl, run_seq h1, h2]
    · rw [hpc2, hR1 _ (by decide)]
    · rw [hst, hY, rev64_swap, bswap_bswap]
    · rw [hR2, hR1 i hi]
    · rw [hZ2 i (by mem_tac), hZ1 i (by mem_tac)]
  · replace hpc1 : s1.PC = base + 0x304#64 := hpc1.trans rfl
    replace hx3 : s1.R 3#5 = 16#64 := hx3.trans rfl
    obtain ⟨s2, e2, h2, he2, hpc2, hw0, hw2, hw1, hR2, hZ2⟩ :=
      tail1_run base s1 e hpc1 h_base hx3 (by rw [hq]; exact ha)
    rw [he2] at h2
    obtain ⟨s3, e3, h3, hpc3, hst, hmem, hsafe, hR3, hZ3⟩ :=
      final_run base s2 e hpc2 (by rw [hR2]; exact hlr) (by rw [hR2]; exact h_out1)
    rw [hR2, hx0] at hst
    refine ⟨s3, e3, ?_, ?_, ?_, fun a h => hmem a (by rwa [hR2, hx0]), hsafe,
      fun i hi => ?_,
      fun i hi => ?_⟩
    · rw [show finSteps 1 = 11 + (23 + 16) from rfl, run_seq h1, run_seq h2, h3]
    · rw [hpc3, hR2, hR1 _ (by decide)]
    · rw [hst, hw0, hw2, hw1, V_eq (hZ2 19#5 (by decide)), hY, hq, h19, h20, h21,
        rev64_swap, bswap_bswap, rev64_eq, tail1_eq, blocks_add, ghash_append]
      simp only [blocks, readTable, List.map]
    · rw [hR3, hR2, hR1 i hi]
    · rw [hZ3 i (by mem_tac), hZ2 i (by mem_tac), hZ1 i (by mem_tac)]
  · replace hpc1 : s1.PC = base + 0x304#64 := hpc1.trans rfl
    replace hx3 : s1.R 3#5 = 32#64 := hx3.trans rfl
    obtain ⟨s2, e2, h2, he2, hpc2, hw0, hw2, hw1, hR2, hZ2⟩ :=
      tail2_run base s1 e hpc1 h_base hx3 (by rw [hq]; exact ha)
    rw [he2] at h2
    obtain ⟨s3, e3, h3, hpc3, hst, hmem, hsafe, hR3, hZ3⟩ :=
      final_run base s2 e hpc2 (by rw [hR2]; exact hlr) (by rw [hR2]; exact h_out1)
    rw [hR2, hx0] at hst
    refine ⟨s3, e3, ?_, ?_, ?_, fun a h => hmem a (by rwa [hR2, hx0]), hsafe,
      fun i hi => ?_,
      fun i hi => ?_⟩
    · rw [show finSteps 2 = 11 + (34 + 16) from rfl, run_seq h1, run_seq h2, h3]
    · rw [hpc3, hR2, hR1 _ (by decide)]
    · rw [hst, hw0, hw2, hw1, V_eq (hZ2 19#5 (by decide)), hY, hq, h19, h20, h21, h22,
        rev64_swap, bswap_bswap]
      simp only [rev64_eq, tail2_eq]
      rw [blocks_add, ghash_append]
      simp only [blocks, readTable, List.map, BitVec.add_assoc, BitVec.reduceAdd,
        Nat.reduceMul]
    · rw [hR3, hR2, hR1 i hi]
    · rw [hZ3 i (by mem_tac), hZ2 i (by mem_tac), hZ1 i (by mem_tac)]
  · replace hpc1 : s1.PC = base + 0x304#64 := hpc1.trans rfl
    replace hx3 : s1.R 3#5 = 48#64 := hx3.trans rfl
    obtain ⟨s2, e2, h2, he2, hpc2, hw0, hw2, hw1, hR2, hZ2⟩ :=
      tail3_run base s1 e hpc1 h_base hx3 (by rw [hq]; exact ha)
    rw [he2] at h2
    obtain ⟨s3, e3, h3, hpc3, hst, hmem, hsafe, hR3, hZ3⟩ :=
      final_run base s2 e hpc2 (by rw [hR2]; exact hlr) (by rw [hR2]; exact h_out1)
    rw [hR2, hx0] at hst
    refine ⟨s3, e3, ?_, ?_, ?_, fun a h => hmem a (by rwa [hR2, hx0]), hsafe,
      fun i hi => ?_,
      fun i hi => ?_⟩
    · rw [show finSteps 3 = 11 + (43 + 16) from rfl, run_seq h1, run_seq h2, h3]
    · rw [hpc3, hR2, hR1 _ (by decide)]
    · rw [hst, hw0, hw2, hw1, V_eq (hZ2 19#5 (by decide)), hY, hq, h19, h20, h21, h22,
        h26, h27, rev64_swap, bswap_bswap]
      simp only [rev64_eq, tail3_eq]
      rw [blocks_add, ghash_append]
      simp only [blocks, readTable, List.map, BitVec.add_assoc, BitVec.reduceAdd,
        Nat.reduceMul]
    · rw [hR3, hR2, hR1 i hi]
    · rw [hZ3 i (by mem_tac), hZ2 i (by mem_tac), hZ1 i (by mem_tac)]
  · omega

theorem spec_four (base : BitVec 64) (s : State) (e : MemEnv) (H : BitVec 128)
    (g r : Nat) (hr : r < 4) (h_pc : s.PC = base) (h_base : base < 0x7fffffffff0000#64)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_table : readTable e.mem (s.R 1#5) 12 = htable H)
    (h_len : s.R 3#5 = BitVec.ofNat 64 (16 * (4 * (g + 1) + r)))
    (h_bound : 16 * (4 * (g + 1) + r) < 2 ^ 64)
    (ha : Access s e (4 * (g + 1) + r)) :
    Spec s e H (4 * (g + 1) + r)
      (run base (40 + ((if g = 0 then 0 else 1 + 50 * g) + finSteps r)) s e) := by
  obtain ⟨t0, t1, t2, t3, t4, t5⟩ := table_eq h_table
  have hge : subC (s.R 3#5) 0x40#64 = true := by
    simp only [subC_eq, decide_eq_true_eq, h_len]; bv_omega
  obtain ⟨s1, e1, h1, he1, hpc1, hx2, hx3, hv0, hv4, hv29, hv31, hv30, hv19, hv20, hv21,
    hv22, hv26, hv27, hv28, hR1, hZ1⟩ := entry4x_run base s e h_pc h_base hge
      ha.hash ha.table (ha.blocks.part (by bv_omega))
  rw [he1] at h1
  have hT1 : Tab s1 H := ⟨hv19, by rw [hv20, t0, swap_swap],
    by rw [hv21, t1], by rw [hv22, t2, swap_swap], by rw [hv26, t3, swap_swap],
    by rw [hv27, t4], by rw [hv28, t5, swap_swap]⟩
  have hC1 : Cur s1 e.mem H (bswap (e.mem.read (s.R 0#5) 128)) (s.R 2#5) :=
    ⟨hx2, by rw [hv0, rev64_eq], hv4, by rw [hv29, t0, t2, t3]; simp only [swap_swap],
      by rw [hv31, t0, t2, t3]; simp only [swap_swap], by rw [hv30, t1, t4]⟩
  have hx0 : s1.R 0#5 = s.R 0#5 := hR1 _ (by decide)
  have hlr : (s1.R 30#5).extractLsb' 55 9 = 0#9 := by rw [hR1 _ (by decide)]; exact h_lr
  obtain _ | g := g
  · have hc : subC (s.R 3#5) 0x80#64 = false := by
      simp only [subC_eq, decide_eq_false_iff_not, h_len]; bv_omega
    rw [hc] at hpc1
    obtain ⟨s2, e2, h2, hpc2, hval, hmem, hsafe, hR2, hZ2⟩ :=
      finish_spec base e H h_base s1 _ _ r hr hpc1 hlr hT1 hC1
        (by rw [hx3, h_len]; bv_omega) (ha.blocks.part (by bv_omega))
        (by rw [hx0]; exact ha.out)
    rw [Spec, if_pos rfl, Nat.zero_add, run_seq h1, h2]
    refine ⟨rfl, ?_, fun i hi => ?_, ?_, fun a h => hmem a (by rwa [hx0]), hsafe,
      fun i hi => ?_⟩
    · rw [hpc2, hR1 _ (by decide)]
    · rw [hR2 i (by mem_tac), hR1 i (by mem_tac)]
    · rw [← hx0, hval, hx0]
    · rw [hZ2 i (by mem_tac), hZ1 i (by mem_tac)]
  · have hc : subC (s.R 3#5) 0x80#64 = true := by
      simp only [subC_eq, decide_eq_true_eq, h_len]; bv_omega
    rw [hc] at hpc1
    obtain ⟨s2, e2, h2, he2, hpc2, hR2, hZ2⟩ := jump_run base s1 e hpc1 h_base
    rw [he2] at h2
    have hT2 : Tab s2 H := hT1.frame (fun i _ => by rw [hZ2])
    have hC2 : Cur s2 e.mem H (bswap (e.mem.read (s.R 0#5) 128)) (s.R 2#5) := by
      simp only [Cur, V, hR2, hZ2]; exact hC1
    obtain ⟨s3, h3, hpc3, hT3, hC3, hx3', hR3, hZ3⟩ :=
      loop_spec base e H h_base r hr g s2 _ _ hpc2 hT2 hC2
        (by rw [hR2, hx3, h_len]; bv_omega) (ha.blocks.part (by bv_omega))
    obtain ⟨s4, e4, h4, hpc4, hval, hmem, hsafe, hR4, hZ4⟩ :=
      finish_spec base e H h_base s3 _ _ r hr hpc3
        (by rw [hR3 _ (by decide), hR2]; exact hlr) hT3 hC3 hx3'
        (ha.blocks.part (by bv_omega))
        (by rw [hR3 _ (by decide), hR2, hx0]; exact ha.out)
    have hx0' : s3.R 0#5 = s.R 0#5 := by rw [hR3 _ (by decide), hR2, hx0]
    rw [Spec, if_neg (by omega), Nat.add_assoc, Nat.add_assoc, run_seq h1, run_seq h2,
      run_seq h3, h4]
    refine ⟨rfl, ?_, fun i hi => ?_, ?_, fun a h => hmem a (by rwa [hx0']), hsafe,
      fun i hi => ?_⟩
    · rw [hpc4, hR3 _ (by decide), hR2, hR1 _ (by decide)]
    · rw [hR4 i (by mem_tac), hR3 i (by mem_tac), hR2, hR1 i (by mem_tac)]
    · rw [hx0'] at hval
      rw [hval, ← ghash_append, show 64 * (g + 1) = 16 * (4 * (g + 1)) by omega,
        ← blocks_add]
      congr 2
      omega
    · rw [hZ4 i (by mem_tac), hZ3 i (by mem_tac), hZ2, hZ1 i (by mem_tac)]

/-- The number of instructions that `gcm_ghash_v8` runs for `n` blocks. -/
def steps (n : Nat) : Nat :=
  if n = 1 then 41 else if n = 2 then 70 else if n = 3 then 89 else
    40 + ((if n < 8 then 0 else 1 + 50 * (n / 4 - 1)) + finSteps (n % 4))

/-- From an entry at `base` below 2^55 - 2^16 with a return address below
2^55, so that every branch target has its top nine bits clear, where `x3` is
the length of `n > 0` blocks and `x1` holds the table that `gcm_init_v8`
computes from the hash key `H`, `gcm_ghash_v8` returns with GHASH under `H`
of the blocks at `x2`, starting from the hash at `x0`, in place of that
hash. The hash and the blocks are read with the byte at the lowest address
most significant. It writes no other memory, no general-purpose register
other than `x1`, `x2`, `x3`, and `x12`, and no vector register from V8 to
V15. It accesses only the hash, the first 96 bytes of the table, and the
blocks. -/
theorem gcm_ghash_v8_correct (base : BitVec 64) (s : State) (e : MemEnv)
    (H : BitVec 128) (n : Nat) (h_pc : s.PC = base)
    (h_base : base < 0x7fffffffff0000#64)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_table : readTable e.mem (s.R 1#5) 12 = htable H)
    (h_len : s.R 3#5 = BitVec.ofNat 64 (16 * n)) (h_n : 0 < n)
    (h_bound : 16 * n < 2 ^ 64) (h_safe : e.safe)
    (h_read_hash : Covers e.readable (s.R 0#5) 16)
    (h_read_table : Covers e.readable (s.R 1#5) 96)
    (h_read_blocks : Covers e.readable (s.R 2#5) (16 * n))
    (h_write_hash : Covers e.writable (s.R 0#5) 16) :
    let r := run base (steps n) s e
    r.outcome = .Retired ∧ r.state.PC = s.R 30#5 ∧
    (∀ i, i ∉ [1#5, 2#5, 3#5, 12#5] → r.state.R i = s.R i) ∧
    bswap (r.env.mem.read (s.R 0#5) 128) =
      ghash H (bswap (e.mem.read (s.R 0#5) 128)) (blocks e.mem (s.R 2#5) n) ∧
    (∀ a, 16#64 ≤ a - s.R 0#5 → r.env.mem a = e.mem a) ∧ r.env.safe ∧
    ∀ i ∈ [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5], r.state.Z i = s.Z i := by
  have ha : Access s e n := ⟨h_read_hash, h_read_table, h_read_blocks, h_write_hash⟩
  suffices h : Spec s e H n (run base (steps n) s e) by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
    exact ⟨h1, h2, h3, h4, h5, h6 h_safe, h7⟩
  rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | h4
  · exact spec_one base s e H h_pc h_base h_lr h_table h_len ha
  · exact spec_two base s e H h_pc h_base h_lr h_table h_len ha
  · exact spec_three base s e H h_pc h_base h_lr h_table h_len ha
  · obtain ⟨g, r, hr, rfl⟩ : ∃ g r, r < 4 ∧ n = 4 * (g + 1) + r :=
      ⟨n / 4 - 1, n % 4, Nat.mod_lt _ (by decide), by omega⟩
    have h_steps : steps (4 * (g + 1) + r) =
        40 + ((if g = 0 then 0 else 1 + 50 * g) + finSteps r) := by
      simp only [steps, if_neg (show 4 * (g + 1) + r ≠ 1 by omega),
        if_neg (show 4 * (g + 1) + r ≠ 2 by omega),
        if_neg (show 4 * (g + 1) + r ≠ 3 by omega),
        show (4 * (g + 1) + r) / 4 - 1 = g by omega,
        show (4 * (g + 1) + r) % 4 = r by omega]
      by_cases hg : g = 0
      · rw [if_pos (by omega), if_pos hg]
      · rw [if_neg (by omega), if_neg hg]
    rw [h_steps]
    exact spec_four base s e H g r hr h_pc h_base h_lr h_table h_len h_bound ha

end AwsLc.GcmGhashV8
