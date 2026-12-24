import AwsLcProofs.GcmInitClmul.Insts
import AwsLcProofs.GcmGmultClmul.Exec
import AwsLcProofs.Memory

/-!
The execution of `gcm_init_clmul` from its entry to its return, as the values it
stores, computed by the operations of its instructions.
-/

namespace AwsLc.GcmInitClmul

open Model Isakit
open GcmGmultClmul (core fold shift reduce)

/-- The value of XMM2 that `gcm_init_clmul` computes from the quadword `l` at
`rsi` and the constant `c` of the reduction. -/
def twistImpl (l c : BitVec 128) : BitVec 128 :=
  let x := swap l
  (shl2d 1 x ||| ushr2d 63 x <<< 64) ^^^ gt4s 0#128 (dup4s 3 x) &&& c

/-- The quadwords that `gcm_init_clmul` stores for the twisted hash key `t`. -/
def values (t : BitVec 128) : List (BitVec 128) :=
  let k := lo (swap t ^^^ t)
  let t2 := core t t k
  let t3 := core t2 t k
  let t4 := core t3 t k
  [t, t2, lo (swap t2 ^^^ t2) ++ hi (swap t ^^^ t),
   t3, t4, lo (swap t4 ^^^ t4) ++ hi (swap t3 ^^^ t3)]

/-- The memory with the quadwords of `l` at `a`, `a + 16`, and so on. -/
def store (m : Memory) (a : BitVec 64) : List (BitVec 128) → Memory
  | [v0, v1, v2, v3, v4, v5] =>
    (((((m.write a 128 v0).write (a + 0x10#64) 128 v1).write (a + 0x20#64) 128
      v2).write (a + 0x30#64) 128 v3).write (a + 0x40#64) 128 v4).write
      (a + 0x50#64) 128 v5
  | _ => m

/-- The state `s'` runs after `s` with the same general-purpose registers, the
same flags except for the resume flag, and the same vector registers except for
the low 128 bits of XMM0 to XMM6. -/
structure Kept (s s' : State) : Prop where
  running : Running s'
  gpr : s'.GPR = s.GPR
  flags : s'.RFLAGS = s.RFLAGS &&& ~~~0x10000#64
  other : ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5] → s'.ZMM i = s.ZMM i
  upper : ∀ i, (s'.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384

theorem Kept.trans {s s' s'' : State} (h : Kept s s') (h' : Kept s' s'') :
    Kept s s'' where
  running := h'.running
  gpr := h'.gpr.trans h.gpr
  flags := by rw [h'.flags, h.flags, BitVec.and_assoc, BitVec.and_self]
  other i hi := (h'.other i hi).trans (h.other i hi)
  upper i := (h'.upper i).trans (h.upper i)

/-- Runs that retire compose. -/
theorem run_trans {base : BitVec 64} {n k : Nat} {s s' : State} {e e' : MemEnv}
    {r : Result MemEnv} (h : run base n s e = ⟨.Retired, s', e', default⟩)
    (h' : run base k s' e' = r) : run base (n + k) s e = r := by
  rw [run_add, h]
  exact h'

/-- Runs the instructions of a segment from its RIP `pc` in a state that runs. -/
macro "segment_run" h:ident pc:ident "[" facts:term,* "]" : tactic => `(tactic| (
  simp only [run, stepi, stepAdvance, isakit_exec, X_setX_other,
    MemEnv.loaded_of_covers, MemEnv.stored_of_covers, $pc:ident,
    $h:ident, $[$facts:term],*, BitVec.xor_self, true_and, ne_eq, BitVec.reduceEq,
    not_false_eq_true]))

/-- Proves what a segment keeps of the state. -/
macro "kept_tac" h:ident : tactic => `(tactic| (
  constructor
  · simp only [isakit_exec, $h:ident]
  · simp only [isakit_exec]
  · simp only [RFLAGS_next, RFLAGS_setX, BitVec.and_assoc, BitVec.and_self]
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
    simp only [ZMM_next, ZMM_setX_other, hi, ne_eq, not_false_eq_true]
  · intro i
    simp only [ZMM_next, upper_setX]))

/-- The offsets of the three multiplications of the function. -/
def mulOffsets : List (BitVec 64) := [0x4a#64, 0x105#64, 0x19e#64]

/-- The product of XMM0 and XMM2 without the reduction, with the sum of the
doublewords of XMM2 in XMM6. -/
theorem product_eq (base o : BitVec 64) (ho : o ∈ mulOffsets) (s : State)
    (e : MemEnv) (h : Running s) (pc : s.RIP = base + o) :
    let p0 := Isakit.clmul 128 (lo (X s 0#5)) (lo (X s 2#5))
    let p1 := Isakit.clmul 128 (hi (X s 0#5)) (hi (X s 2#5))
    let q := Isakit.clmul 128 (lo (swap (X s 0#5) ^^^ X s 0#5)) (lo (X s 6#5)) ^^^
      p0 ^^^ p1
    ∃ s', run base 13 s e = ⟨.Retired, s', e, default⟩ ∧ Kept s s' ∧
      s'.RIP = base + (o + 0x3d#64) ∧ X s' 0#5 = p0 ^^^ q <<< 64 ∧
      X s' 1#5 = p1 ^^^ q >>> 64 ∧ X s' 2#5 = X s 2#5 ∧ X s' 5#5 = X s 5#5 ∧
      X s' 6#5 = X s 6#5 := by
  intro p0 p1 q
  simp only [mulOffsets, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;>
  · segment_run h pc [true_and]
    refine ⟨_, rfl, by kept_tac h, ?_⟩
    simp only [isakit_exec, X_setX_other, pc, ne_eq, BitVec.reduceEq,
      not_false_eq_true, true_and, and_true]
    exact ⟨rfl, rfl⟩

/-- The first phase of the reduction. -/
theorem fold_eq (base o : BitVec 64) (ho : o ∈ mulOffsets) (s : State)
    (e : MemEnv) (h : Running s) (pc : s.RIP = base + (o + 0x3d#64)) :
    ∃ s', run base 12 s e = ⟨.Retired, s', e, default⟩ ∧ Kept s s' ∧
      s'.RIP = base + (o + 0x72#64) ∧
      X s' 0#5 = fold (X s 0#5) <<< 64 ^^^ X s 0#5 ∧
      X s' 1#5 = X s 1#5 ^^^ fold (X s 0#5) >>> 64 ∧ X s' 2#5 = X s 2#5 ∧
      X s' 5#5 = X s 5#5 ∧ X s' 6#5 = X s 6#5 := by
  simp only [mulOffsets, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;>
  · simp only [BitVec.reduceAdd] at pc
    segment_run h pc [true_and]
    refine ⟨_, rfl, by kept_tac h, ?_⟩
    simp only [isakit_exec, X_setX_other, pc, ne_eq, BitVec.reduceEq,
      not_false_eq_true, true_and, and_true]
    exact ⟨rfl, rfl⟩

/-- The second phase of the reduction. -/
theorem shift_eq (base o : BitVec 64) (ho : o ∈ mulOffsets) (s : State)
    (e : MemEnv) (h : Running s) (pc : s.RIP = base + (o + 0x72#64)) :
    ∃ s', run base 8 s e = ⟨.Retired, s', e, default⟩ ∧ Kept s s' ∧
      s'.RIP = base + (o + 0x95#64) ∧
      X s' 0#5 = shift (X s 0#5) ^^^ (X s 1#5 ^^^ X s 0#5) ∧
      X s' 2#5 = X s 2#5 ∧ X s' 5#5 = X s 5#5 ∧ X s' 6#5 = X s 6#5 := by
  simp only [mulOffsets, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl <;>
  · simp only [BitVec.reduceAdd] at pc
    segment_run h pc [true_and]
    refine ⟨_, rfl, by kept_tac h, ?_⟩
    simp only [isakit_exec, X_setX_other, pc, ne_eq, BitVec.reduceEq,
      not_false_eq_true, true_and, and_true]
    rfl

/-- A multiplication of XMM0 by XMM2, with the reduction. -/
theorem mul_eq (base o : BitVec 64) (ho : o ∈ mulOffsets) (s : State)
    (e : MemEnv) (h : Running s) (pc : s.RIP = base + o) :
    ∃ s', run base 33 s e = ⟨.Retired, s', e, default⟩ ∧ Kept s s' ∧
      s'.RIP = base + (o + 0x95#64) ∧
      X s' 0#5 = core (X s 0#5) (X s 2#5) (lo (X s 6#5)) ∧
      X s' 2#5 = X s 2#5 ∧ X s' 5#5 = X s 5#5 ∧ X s' 6#5 = X s 6#5 := by
  obtain ⟨a, ha, ka, pa, a0, a1, a2, a5, a6⟩ := product_eq base o ho s e h pc
  obtain ⟨b, hb, kb, pb, b0, b1, b2, b5, b6⟩ := fold_eq base o ho a e ka.running pa
  obtain ⟨c, hc, kc, pc', c0, c2, c5, c6⟩ := shift_eq base o ho b e kb.running pb
  refine ⟨c, run_trans ha (run_trans hb hc), (ka.trans kb).trans kc, pc', ?_,
    by rw [c2, b2, a2], by rw [c5, b5, a5], by rw [c6, b6, a6]⟩
  rw [c0, b0, b1, a0, a1]
  rfl

/-- The twisted hash key in XMM0 and XMM2 and the sum of its doublewords in
XMM6. -/
theorem twist_eq (base : BitVec 64) (s : State) (e : MemEnv) (c : BitVec 128)
    (h : Running s) (pc : s.RIP = base) (h_base : base.extractLsb' 0 4 = 0#4)
    (h_const : User (base - 0x1110#64) 16) (h_key : User (s.GPR 6#5) 16)
    (h_bytes : e.mem.read (base - 0x1110#64) 128 = c)
    (h_read_const : Covers e.readable (base - 0x1110#64) 16)
    (h_read_key : Covers e.readable (s.GPR 6#5) 16) :
    ∃ s', run base 16 s e = ⟨.Retired, s', e, default⟩ ∧ Kept s s' ∧
      s'.RIP = base + 0x4a#64 ∧
      X s' 0#5 = twistImpl (e.mem.read (s.GPR 6#5) 128) c ∧
      X s' 2#5 = twistImpl (e.mem.read (s.GPR 6#5) 128) c ∧
      X s' 6#5 = swap (twistImpl (e.mem.read (s.GPR 6#5) 128) c) ^^^
        twistImpl (e.mem.read (s.GPR 6#5) 128) c := by
  have h_align : (base - 0x1110#64).extractLsb' 0 4 = 0#4 := by bv_decide
  segment_run h pc [h_align, h_const, h_key, h_bytes, h_read_const, h_read_key]
  refine ⟨_, rfl, by kept_tac h, ?_⟩
  simp only [isakit_exec, X_setX_other, pc, ne_eq, BitVec.reduceEq,
    not_false_eq_true, true_and]
  exact ⟨rfl, rfl, rfl⟩

/-- The stores of the first three quadwords. -/
theorem store_first_eq (base : BitVec 64) (s : State) (e : MemEnv)
    (h : Running s) (pc : s.RIP = base + 0xdf#64) (h_table : User (s.GPR 7#5) 96)
    (h_out : Covers e.writable (s.GPR 7#5) 96) :
    ∃ s', run base 8 s e = ⟨.Retired, s',
        { e with
          mem := ((e.mem.write (s.GPR 7#5) 128 (X s 2#5)).write
            (s.GPR 7#5 + 0x10#64) 128 (X s 0#5)).write (s.GPR 7#5 + 0x20#64) 128
            (lo (swap (X s 0#5) ^^^ X s 0#5) ++ hi (swap (X s 2#5) ^^^ X s 2#5)) },
        default⟩ ∧ Kept s s' ∧ s'.RIP = base + 0x105#64 ∧
      X s' 0#5 = X s 0#5 ∧ X s' 2#5 = X s 2#5 ∧ X s' 6#5 = X s 6#5 := by
  have t0 : User (s.GPR 7#5) 16 := h_table.prefix 16 (by decide)
  have t1 : User (s.GPR 7#5 + 0x10#64) 16 := h_table.part _ 16 (by decide)
  have t2 : User (s.GPR 7#5 + 0x20#64) 16 := h_table.part _ 16 (by decide)
  have c0 : Covers e.writable (s.GPR 7#5) 16 := h_out.part (by bv_omega)
  have c1 : Covers e.writable (s.GPR 7#5 + 0x10#64) 16 := h_out.part (by bv_omega)
  have c2 : Covers e.writable (s.GPR 7#5 + 0x20#64) 16 := h_out.part (by bv_omega)
  segment_run h pc [t0, t1, t2, c0, c1, c2]
  refine ⟨_, rfl, by kept_tac h, ?_⟩
  simp only [isakit_exec, X_setX_other, pc, ne_eq, BitVec.reduceEq,
    not_false_eq_true, and_self]

/-- The copy of the third power before the last multiplication. -/
theorem copy_eq (base : BitVec 64) (s : State) (e : MemEnv) (h : Running s)
    (pc : s.RIP = base + 0x19a#64) :
    ∃ s', run base 1 s e = ⟨.Retired, s', e, default⟩ ∧ Kept s s' ∧
      s'.RIP = base + 0x19e#64 ∧ X s' 0#5 = X s 0#5 ∧ X s' 2#5 = X s 2#5 ∧
      X s' 5#5 = X s 0#5 ∧ X s' 6#5 = X s 6#5 := by
  segment_run h pc [true_and]
  refine ⟨_, rfl, by kept_tac h, ?_⟩
  simp only [isakit_exec, X_setX_other, pc, ne_eq, BitVec.reduceEq,
    not_false_eq_true, and_self]

/-- The stores of the last three quadwords. -/
theorem store_last_eq (base : BitVec 64) (s : State) (e : MemEnv)
    (h : Running s) (pc : s.RIP = base + 0x233#64)
    (h_table : User (s.GPR 7#5) 96)
    (h_out : Covers e.writable (s.GPR 7#5) 96) :
    ∃ s', run base 8 s e = ⟨.Retired, s',
        { e with
          mem := ((e.mem.write (s.GPR 7#5 + 0x30#64) 128 (X s 5#5)).write
            (s.GPR 7#5 + 0x40#64) 128 (X s 0#5)).write (s.GPR 7#5 + 0x50#64) 128
            (lo (swap (X s 0#5) ^^^ X s 0#5) ++ hi (swap (X s 5#5) ^^^ X s 5#5)) },
        default⟩ ∧ Kept s s' ∧ s'.RIP = base + 0x25a#64 := by
  have t3 : User (s.GPR 7#5 + 0x30#64) 16 := h_table.part _ 16 (by decide)
  have t4 : User (s.GPR 7#5 + 0x40#64) 16 := h_table.part _ 16 (by decide)
  have t5 : User (s.GPR 7#5 + 0x50#64) 16 := h_table.part _ 16 (by decide)
  have c3 : Covers e.writable (s.GPR 7#5 + 0x30#64) 16 := h_out.part (by bv_omega)
  have c4 : Covers e.writable (s.GPR 7#5 + 0x40#64) 16 := h_out.part (by bv_omega)
  have c5 : Covers e.writable (s.GPR 7#5 + 0x50#64) 16 := h_out.part (by bv_omega)
  segment_run h pc [t3, t4, t5, c3, c4, c5]
  refine ⟨_, rfl, by kept_tac h, ?_⟩
  simp only [isakit_exec, pc]

/-- The return. -/
theorem ret_eq (base : BitVec 64) (s : State) (e : MemEnv) (h : Running s)
    (pc : s.RIP = base + 0x25a#64) (h_sp : User (s.GPR 4#5) 8)
    (h_ret : User (e.mem.read (s.GPR 4#5) 64) 1)
    (h_read_sp : Covers e.readable (s.GPR 4#5) 8) :
    ∃ s', run base 1 s e = ⟨.Retired, s', e, default⟩ ∧
      s'.RIP = e.mem.read (s.GPR 4#5) 64 ∧
      s'.GPR = Isakit.update s.GPR 4#5 (s.GPR 4#5 + 8#64) ∧
      s'.RFLAGS = s.RFLAGS &&& ~~~0x10000#64 ∧ s'.ZMM = s.ZMM := by
  segment_run h pc [h_sp, h_ret, h_read_sp]
  exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- From an entry at an aligned `base`, `gcm_init_clmul` returns to the address
at `rsp` with the values for the quadword at `rsi` in the six quadwords at
`rdi`. -/
theorem run_eq (base : BitVec 64) (s : State) (e : MemEnv) (c : BitVec 128)
    (pc : s.RIP = base) (h : Running s) (h_base : base.extractLsb' 0 4 = 0#4)
    (h_const : User (base - 0x1110#64) 16) (h_key : User (s.GPR 6#5) 16)
    (h_table : User (s.GPR 7#5) 96) (h_sp : User (s.GPR 4#5) 8)
    (h_ret : User (e.mem.read (s.GPR 4#5) 64) 1)
    (h_sep : 96 ≤ (s.GPR 4#5 - s.GPR 7#5).toNat ∧
      8 ≤ (s.GPR 7#5 - s.GPR 4#5).toNat)
    (h_bytes : e.mem.read (base - 0x1110#64) 128 = c)
    (h_read_const : Covers e.readable (base - 0x1110#64) 16)
    (h_read_key : Covers e.readable (s.GPR 6#5) 16)
    (h_read_sp : Covers e.readable (s.GPR 4#5) 8)
    (h_out : Covers e.writable (s.GPR 7#5) 96) :
    let r := run base program.length s e
    r.outcome = .Retired ∧ r.state.RIP = e.mem.read (s.GPR 4#5) 64 ∧
    r.state.GPR = Isakit.update s.GPR 4#5 (s.GPR 4#5 + 8#64) ∧
    r.env = { e with
      mem := store e.mem (s.GPR 7#5)
        (values (twistImpl (e.mem.read (s.GPR 6#5) 128) c)) } ∧
    r.state.RFLAGS = s.RFLAGS &&& ~~~0x10000#64 ∧
    (∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5] → r.state.ZMM i = s.ZMM i) ∧
    ∀ i, (r.state.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384 := by
  intro r
  obtain ⟨s1, h1, k1, p1, a0, a2, a6⟩ :=
    twist_eq base s e c h pc h_base h_const h_key h_bytes h_read_const h_read_key
  obtain ⟨s2, h2, k2, p2, b0, b2, -, b6⟩ :=
    mul_eq base 0x4a#64 (by decide) s1 e k1.running p1
  have k := k1.trans k2
  obtain ⟨s3, h3, k3, p3, c0, c2, c6⟩ :=
    store_first_eq base s2 e k.running p2 (k.gpr ▸ h_table) (k.gpr ▸ h_out)
  rw [k.gpr] at h3
  generalize hm1 : Memory.write _ (s.GPR 7#5 + 0x20#64) 128 _ = m1 at h3
  obtain ⟨s4, h4, k4, p4, d0, d2, -, d6⟩ :=
    mul_eq base 0x105#64 (by decide) s3 { e with mem := m1 } k3.running p3
  obtain ⟨s5, h5, k5, p5, e0, e2, e5, e6⟩ := 
    copy_eq base s4 { e with mem := m1 } k4.running p4
  obtain ⟨s6, h6, k6, p6, f0, -, f5, -⟩ :=
    mul_eq base 0x19e#64 (by decide) s5 { e with mem := m1 } k5.running p5
  have k' := (((k.trans k3).trans k4).trans k5).trans k6
  obtain ⟨s7, h7, k7, p7⟩ :=
    store_last_eq base s6 { e with mem := m1 } k'.running p6 (k'.gpr ▸ h_table)
      (k'.gpr ▸ h_out)
  have k'' := k'.trans k7
  rw [k'.gpr] at h7
  generalize hm : Memory.write _ (s.GPR 7#5 + 0x50#64) 128 _ = m' at h7
  have h_read : m'.read (s.GPR 4#5) 64 = e.mem.read (s.GPR 4#5) 64 := by
    subst hm hm1
    simp (disch := bv_omega) only [Memory.read_write_of_disjoint]
  have h_env : m' = store e.mem (s.GPR 7#5)
      (values (twistImpl (e.mem.read (s.GPR 6#5) 128) c)) := by
    subst hm hm1
    rw [f5, f0, e0, e2, e5, e6, d0, d2, d6, c0, c2, c6, b0, b2, b6, a0, a2, a6]
    rfl
  obtain ⟨s8, h8, p8, g8, f8, z8⟩ := 
    ret_eq base s7 { e with mem := m' } k''.running p7 (k''.gpr ▸ h_sp)
      (by simp only [k''.gpr, h_read]; exact h_ret) (k''.gpr ▸ h_read_sp)
  have h_run : r = ⟨.Retired, s8, { e with mem := m' }, default⟩ := by
    simp only [r]
    rw [show program.length = 16 + (33 + (8 + (33 + (1 + (33 + (8 + 1)))))) from rfl]
    exact run_trans h1 (run_trans h2 (run_trans h3 (run_trans h4 (run_trans h5
      (run_trans h6 (run_trans h7 h8))))))
  rw [h_run]
  refine ⟨rfl, ?_, ?_, by rw [h_env], ?_, ?_, ?_⟩
  · simp only [p8, k''.gpr, h_read]
  · rw [g8, k''.gpr]
  · rw [f8, k''.flags, BitVec.and_assoc, BitVec.and_self]
  · simpa only [z8] using k''.other
  · simpa only [z8] using k''.upper

end AwsLc.GcmInitClmul
