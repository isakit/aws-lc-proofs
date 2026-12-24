import AwsLcProofs.GcmGhashV8.Insts
import AwsLcProofs.Memory

/-!
The execution of `gcm_ghash_v8` and `gcm_ghash_v8_4x` in segments of
straight-line code, each from a state with arbitrary values in its registers
to the next branch on the length or the return. The values that a segment
computes are stated with the operations of its instructions.
-/

set_option linter.unusedSimpArgs false

namespace AwsLc.GcmGhashV8

open Model Isakit

/-- The constant of the reduction, 0xc2 in the top byte of each doubleword. -/
def C0 : BitVec 128 := shl2d 57 (bytes16 0xe1#8)

/-! The unreduced products of a block by a twisted power of the hash key `t`,
or by the sums of the doublewords `k` from the table. The block is given as
`r`, its doublewords swapped, which is how the loads put it in a register. -/

/-- The product of the low doublewords. -/
def pL (t r : BitVec 128) : BitVec 128 := Isakit.clmul 128 (lo t) (lo (swap r))

/-- The product of the high doublewords. -/
def pH (t r : BitVec 128) : BitVec 128 := Isakit.clmul 128 (hi t) (hi (swap r))

/-- The middle product with the low doubleword of `k`. -/
def pML (k r : BitVec 128) : BitVec 128 := Isakit.clmul 128 (lo k) (lo (r ^^^ swap r))

/-- The middle product with the high doubleword of `k`. -/
def pMH (k r : BitVec 128) : BitVec 128 := Isakit.clmul 128 (hi k) (hi (r ^^^ swap r))

/-- The reduction of the unreduced products `v0`, `v2`, and `v1` of
Karatsuba multiplication by the constant `v19`. -/
def red (v0 v2 v1 v19 : BitVec 128) : BitVec 128 :=
  let v17 : BitVec 128 := lo v2 ++ hi v0
  let v18 := v0 ^^^ v2
  let v1 := v1 ^^^ v17
  let v1 := v1 ^^^ v18
  let v18 := Isakit.clmul 128 (lo v0) (lo v19)
  let v2 : BitVec 128 := hi v2 ++ hi v1
  let v1 : BitVec 128 := lo v0 ++ lo v1
  let v0 := v1 ^^^ v18
  let v18 := swap v0
  let v0 := Isakit.clmul 128 (lo v0) (lo v19)
  let v18 := v18 ^^^ v2
  v0 ^^^ v18

/-- The reduction at the exit of the loop of `gcm_ghash_v8`, which sums the
last two values in the other order. -/
def red' (v0 v2 v1 v19 : BitVec 128) : BitVec 128 :=
  let v17 : BitVec 128 := lo v2 ++ hi v0
  let v18 := v0 ^^^ v2
  let v1 := v1 ^^^ v17
  let v1 := v1 ^^^ v18
  let v18 := Isakit.clmul 128 (lo v0) (lo v19)
  let v2 : BitVec 128 := hi v2 ++ hi v1
  let v1 : BitVec 128 := lo v0 ++ lo v1
  let v0 := v1 ^^^ v18
  let v18 := swap v0
  let v0 := Isakit.clmul 128 (lo v0) (lo v19)
  let v2 := v2 ^^^ v18
  v0 ^^^ v2

/-- The hash that the odd block of `gcm_ghash_v8` computes from the hash `v0`,
the block `v3`, and the block with its doublewords swapped `v16`. -/
def tail (v0 v3 v16 v19 v20 v21 : BitVec 128) : BitVec 128 :=
  let v18 := swap v0
  let v3 := v3 ^^^ v0
  let v17 := v16 ^^^ v18
  let v0 := Isakit.clmul 128 (lo v20) (lo v3)
  let v17 := v17 ^^^ v3
  let v2 := Isakit.clmul 128 (hi v20) (hi v3)
  let v1 := Isakit.clmul 128 (lo v21) (lo v17)
  red v0 v2 v1 v19

/-- The hash that the loop of `gcm_ghash_v8` computes from the hash `v0`, the
block `v3`, and the next block with its doublewords swapped `v17`. -/
def pair (v0 v3 v17 v19 v20 v21 v22 : BitVec 128) : BitVec 128 :=
  let v3 := v3 ^^^ v0
  let v18 := swap v3 ^^^ v3
  red' (Isakit.clmul 128 (lo v22) (lo v3) ^^^ pL v20 v17)
    (Isakit.clmul 128 (hi v22) (hi v3) ^^^ pH v20 v17)
    (Isakit.clmul 128 (hi v21) (hi v18) ^^^ pML v21 v17) v19

/-- The unreduced low products of three blocks of `gcm_ghash_v8_4x` with
their doublewords swapped, `v5` by `v26`, `v6` by `v22`, and `v7` by `v20`. -/
def accLo (v5 v6 v7 v20 v22 v26 : BitVec 128) : BitVec 128 :=
  pL v20 v7 ^^^ pL v22 v6 ^^^ pL v26 v5

/-- The unreduced high products of three blocks. -/
def accHi (v5 v6 v7 v20 v22 v26 : BitVec 128) : BitVec 128 :=
  pH v20 v7 ^^^ pH v22 v6 ^^^ pH v26 v5

/-- The unreduced middle products of three blocks. -/
def accMid (v5 v6 v7 v21 v27 : BitVec 128) : BitVec 128 :=
  pML v21 v7 ^^^ pMH v21 v6 ^^^ pML v27 v5

theorem ite_not_eq_true {α : Type} (c : Bool) (a b : α) :
    (if (!c) = true then a else b) = if c = true then b else a := by
  cases c <;> rfl

/-- Runs the instructions of a segment from a state at its first
instruction, and leaves the values of the state after it. The second list has
the ranges of memory that the segment accesses. -/
macro "exec_seg" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" "[" cs:term,* "]" :
    tactic => `(tactic| (
  simp (config := { maxSteps := 4000000 }) (disch := first
    | (simp only [Isakit.reduceUpdate, $hs,*]; done)
    | bv_decide) only [run, stepi, stepAdvance, isakit_exec, setV, V,
    low128_append, BitVec.sub_add_cancel, Bool.not_true, Bool.not_false,
    Bool.false_eq_true, Bool.true_eq_false, ite_not_eq_true, $hs,*]
  refine ⟨_, _, rfl, ?_⟩
  simp only [Isakit.reduceUpdate, V, low128_append, MemEnv.mem_stored,
    MemEnv.safe_stored, MemEnv.writable_stored, read_write_pair, hi_append_lo,
    true_and, and_true, $hs,*]
  repeat' apply And.intro
  all_goals first
    | (simp (disch := covers_tac [$cs,*]) only [MemEnv.loaded_of_covers]; done)
    | rfl
    | (intro h; safe_tac [$cs,*]; done)
    | (intro i hi
       simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hi
       simp [Isakit.update_apply, hi])
    | (intro a ha; exact write_pair_apply _ _ _ _ _ ha)))

set_option maxRecDepth 100000

/-- The entry of `gcm_ghash_v8` for fewer than 64 bytes loads the hash, the
first block, and the first three quadwords of the table, and branches to the
odd block for fewer than 32 bytes. -/
theorem entry_run (base : BitVec 64) (s : State) (e : MemEnv) (h_pc : s.PC = base)
    (h_base : base < 0x7fffffffff0000#64) (h_lt : subC (s.R 3#5) 0x40#64 = false)
    (h_x0 : Covers e.readable (s.R 0#5) 16)
    (h_x1 : Covers e.readable (s.R 1#5) 96)
    (h_x2 : Covers e.readable (s.R 2#5) 16) :
    ∃ s' e', run base 18 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = (if subC (s.R 3#5) 0x20#64 then base + 0x48#64 else base + 0x110#64) ∧
      s'.R 2#5 = s.R 2#5 + 16#64 ∧ s'.R 3#5 = s.R 3#5 - 0x20#64 ∧
      s'.R 12#5 = (if s.R 3#5 - 0x20#64 == 0#64 then 0#64 else 16#64) ∧
      V s' 0#5 = rev64 (swap (e.mem.read (s.R 0#5) 128)) ∧
      V s' 3#5 = swap (rev64 (e.mem.read (s.R 2#5) 128)) ∧
      V s' 16#5 = rev64 (e.mem.read (s.R 2#5) 128) ∧
      V s' 19#5 = C0 ∧
      V s' 20#5 = swap (e.mem.read (s.R 1#5) 128) ∧
      V s' 21#5 = e.mem.read (s.R 1#5 + 16#64) 128 ∧
      V s' 22#5 = swap (e.mem.read (s.R 1#5 + 32#64) 128) ∧
      (∀ i, i ∉ [1#5, 2#5, 3#5, 12#5] → s'.R i = s.R i) ∧
      ∀ i, i ∉ [0#5, 3#5, 16#5, 19#5, 20#5, 21#5, 22#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_lt] [h_x0, h_x1, h_x2]

/-- The loop of `gcm_ghash_v8` for 32 or 48 bytes runs once, hashes two
blocks, loads the third block, and branches to the store for 32 bytes or to
the odd block for 48. -/
theorem pair_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x48#64) (h_base : base < 0x7fffffffff0000#64)
    (h_lt : subC (s.R 3#5) 0x20#64 = false)
    (h_x2 : Covers e.readable (s.R 2#5) 16)
    (h_next : Covers e.readable (s.R 2#5 + s.R 12#5) 16) :
    ∃ s' e', run base 48 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = (if s.R 3#5 == 0#64 then base + 0x15c#64 else base + 0x110#64) ∧
      V s' 0#5 = pair (V s 0#5) (V s 3#5) (rev64 (e.mem.read (s.R 2#5) 128)) (V s 19#5)
        (V s 20#5) (V s 21#5) (V s 22#5) ∧
      V s' 3#5 = swap (rev64 (e.mem.read (s.R 2#5 + s.R 12#5) 128)) ∧
      V s' 16#5 = rev64 (e.mem.read (s.R 2#5 + s.R 12#5) 128) ∧
      (∀ i, i ∉ [2#5, 3#5, 12#5] → s'.R i = s.R i) ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5] →
        s'.Z i = s.Z i := by
  exec_seg [h_pc, h_lt] [h_x2, h_next]

/-- The odd block of `gcm_ghash_v8` hashes the block in `v3` and stores the
hash. -/
theorem tail_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x110#64) (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_out : Covers e.writable (s.R 0#5) 16) :
    ∃ s' e', run base 23 s e = ⟨.Retired, s', e'⟩ ∧ s'.PC = s.R 30#5 ∧
      e'.mem.read (s.R 0#5) 128 = swap (rev64 (tail (V s 0#5) (V s 3#5) (V s 16#5)
        (V s 19#5) (V s 20#5) (V s 21#5))) ∧
      (∀ a, 16#64 ≤ a - s.R 0#5 → e'.mem a = e.mem a) ∧
      (e.safe → e'.safe) ∧ s'.R = s.R ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 17#5, 18#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_lr] [h_out]

/-- The store of the hash at the end of `gcm_ghash_v8`. -/
theorem store_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x15c#64) (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_out : Covers e.writable (s.R 0#5) 16) :
    ∃ s' e', run base 4 s e = ⟨.Retired, s', e'⟩ ∧ s'.PC = s.R 30#5 ∧
      e'.mem.read (s.R 0#5) 128 = swap (rev64 (V s 0#5)) ∧
      (∀ a, 16#64 ≤ a - s.R 0#5 → e'.mem a = e.mem a) ∧
      (e.safe → e'.safe) ∧ s'.R = s.R ∧
      ∀ i, i ∉ [0#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_lr] [h_out]

/-- The entry of `gcm_ghash_v8` for 64 bytes or more branches to
`gcm_ghash_v8_4x`, which loads the hash, the first four blocks, and the first
six quadwords of the table, computes the unreduced products of the last three
blocks, and branches past the loop for fewer than 128 bytes. -/
theorem entry4x_run (base : BitVec 64) (s : State) (e : MemEnv) (h_pc : s.PC = base)
    (h_base : base < 0x7fffffffff0000#64) (h_ge : subC (s.R 3#5) 0x40#64 = true)
    (h_x0 : Covers e.readable (s.R 0#5) 16)
    (h_x1 : Covers e.readable (s.R 1#5) 96)
    (h_x2 : Covers e.readable (s.R 2#5) 64) :
    ∃ s' e', run base 40 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = (if subC (s.R 3#5) 0x80#64 then base + 0x208#64 else base + 0x2d8#64) ∧
      s'.R 2#5 = s.R 2#5 + 64#64 ∧ s'.R 3#5 = s.R 3#5 - 0x80#64 ∧
      V s' 0#5 = rev64 (e.mem.read (s.R 0#5) 128) ∧
      V s' 4#5 = rev64 (e.mem.read (s.R 2#5) 128) ∧
      V s' 29#5 = accLo (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))
        (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) (rev64 (e.mem.read (s.R 2#5 + 48#64) 128))
        (swap (e.mem.read (s.R 1#5) 128)) (swap (e.mem.read (s.R 1#5 + 32#64) 128))
        (swap (e.mem.read (s.R 1#5 + 48#64) 128)) ∧
      V s' 31#5 = accHi (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))
        (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) (rev64 (e.mem.read (s.R 2#5 + 48#64) 128))
        (swap (e.mem.read (s.R 1#5) 128)) (swap (e.mem.read (s.R 1#5 + 32#64) 128))
        (swap (e.mem.read (s.R 1#5 + 48#64) 128)) ∧
      V s' 30#5 = accMid (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))
        (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) (rev64 (e.mem.read (s.R 2#5 + 48#64) 128))
        (e.mem.read (s.R 1#5 + 16#64) 128) (e.mem.read (s.R 1#5 + 64#64) 128) ∧
      V s' 19#5 = C0 ∧
      V s' 20#5 = swap (e.mem.read (s.R 1#5) 128) ∧
      V s' 21#5 = e.mem.read (s.R 1#5 + 16#64) 128 ∧
      V s' 22#5 = swap (e.mem.read (s.R 1#5 + 32#64) 128) ∧
      V s' 26#5 = swap (e.mem.read (s.R 1#5 + 48#64) 128) ∧
      V s' 27#5 = e.mem.read (s.R 1#5 + 64#64) 128 ∧
      V s' 28#5 = swap (e.mem.read (s.R 1#5 + 80#64) 128) ∧
      (∀ i, i ∉ [1#5, 2#5, 3#5] → s'.R i = s.R i) ∧
      ∀ i, i ∉ [0#5, 4#5, 5#5, 6#5, 7#5, 16#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5,
        25#5, 26#5, 27#5, 28#5, 29#5, 30#5, 31#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_ge] [h_x0, h_x1, h_x2]

/-- The branch to the loop of `gcm_ghash_v8_4x`. -/
theorem jump_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x208#64) (h_base : base < 0x7fffffffff0000#64) :
    ∃ s' e', run base 1 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = base + 0x210#64 ∧ s'.R = s.R ∧ s'.Z = s.Z := by
  exec_seg [h_pc] []

/-- An iteration of the loop of `gcm_ghash_v8_4x` reduces the products of the
current four blocks, loads the next four, and computes the unreduced products
of the last three of them. -/
theorem loop_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x210#64) (h_base : base < 0x7fffffffff0000#64)
    (h_x2 : Covers e.readable (s.R 2#5) 64) :
    ∃ s' e', run base 50 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = (if subC (s.R 3#5) 0x40#64 then base + 0x210#64 else base + 0x2d8#64) ∧
      s'.R 2#5 = s.R 2#5 + 64#64 ∧ s'.R 3#5 = s.R 3#5 - 0x40#64 ∧
      V s' 0#5 = swap (red (pL (V s 28#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 29#5)
        (pH (V s 28#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 31#5)
        (pMH (V s 27#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 30#5) (V s 19#5)) ∧
      V s' 4#5 = rev64 (e.mem.read (s.R 2#5) 128) ∧
      V s' 29#5 = accLo (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))
        (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) (rev64 (e.mem.read (s.R 2#5 + 48#64) 128))
        (V s 20#5) (V s 22#5) (V s 26#5) ∧
      V s' 31#5 = accHi (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))
        (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) (rev64 (e.mem.read (s.R 2#5 + 48#64) 128))
        (V s 20#5) (V s 22#5) (V s 26#5) ∧
      V s' 30#5 = accMid (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))
        (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) (rev64 (e.mem.read (s.R 2#5 + 48#64) 128))
        (V s 21#5) (V s 27#5) ∧
      (∀ i, i ∉ [2#5, 3#5] → s'.R i = s.R i) ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 23#5, 24#5,
        25#5, 29#5, 30#5, 31#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc] [h_x2]

/-- At the exit of the loop of `gcm_ghash_v8_4x`, the unreduced products of
the four blocks that the last iteration loaded, and a branch to the
reduction when no blocks are left after them. -/
theorem exit_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x2d8#64) (h_base : base < 0x7fffffffff0000#64) :
    ∃ s' e', run base 11 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = (if s.R 3#5 + 0x40#64 == 0#64 then base + 0x484#64 else base + 0x304#64) ∧
      s'.R 3#5 = s.R 3#5 + 0x40#64 ∧
      V s' 0#5 = pL (V s 28#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 29#5 ∧
      V s' 2#5 = pH (V s 28#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 31#5 ∧
      V s' 1#5 = pMH (V s 27#5) (V s 4#5 ^^^ V s 0#5) ^^^ V s 30#5 ∧
      (∀ i, i ∉ [3#5] → s'.R i = s.R i) ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 16#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc] []

/-- The last block of `gcm_ghash_v8_4x` after the loop. -/
theorem tail1_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x304#64) (h_base : base < 0x7fffffffff0000#64)
    (h_len : s.R 3#5 = 16#64)
    (h_x2 : Covers e.readable (s.R 2#5) 16) :
    ∃ s' e', run base 23 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = base + 0x484#64 ∧
      V s' 0#5 = pL (V s 20#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
        swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ∧
      V s' 2#5 = pH (V s 20#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
        swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ∧
      V s' 1#5 = pML (V s 21#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
        swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ∧
      s'.R = s.R ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 16#5, 17#5, 18#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_len, subC, BitVec.reduceULE, BitVec.reduceSub, BitVec.reduceBEq] [h_x2]

/-- The last two blocks of `gcm_ghash_v8_4x` after the loop. -/
theorem tail2_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x304#64) (h_base : base < 0x7fffffffff0000#64)
    (h_len : s.R 3#5 = 32#64)
    (h_x2 : Covers e.readable (s.R 2#5) 32) :
    ∃ s' e', run base 34 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = base + 0x484#64 ∧
      V s' 0#5 = pL (V s 22#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
          swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ^^^
        pL (V s 20#5) (rev64 (e.mem.read (s.R 2#5 + 16#64) 128)) ∧
      V s' 2#5 = pH (V s 22#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
          swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ^^^
        pH (V s 20#5) (rev64 (e.mem.read (s.R 2#5 + 16#64) 128)) ∧
      V s' 1#5 = pMH (V s 21#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
          swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ^^^
        pML (V s 21#5) (rev64 (e.mem.read (s.R 2#5 + 16#64) 128)) ∧
      s'.R = s.R ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5, 18#5, 23#5, 29#5, 30#5,
        31#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_len, subC, BitVec.reduceULE, BitVec.reduceSub, BitVec.reduceBEq] [h_x2]

/-- The last three blocks of `gcm_ghash_v8_4x` after the loop. -/
theorem tail3_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x304#64) (h_base : base < 0x7fffffffff0000#64)
    (h_len : s.R 3#5 = 48#64)
    (h_x2 : Covers e.readable (s.R 2#5) 48) :
    ∃ s' e', run base 43 s e = ⟨.Retired, s', e'⟩ ∧ e' = e ∧
      s'.PC = base + 0x484#64 ∧
      V s' 0#5 = pL (V s 26#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
          swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ^^^
        (pL (V s 20#5) (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) ^^^
          pL (V s 22#5) (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))) ∧
      V s' 2#5 = pH (V s 26#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
          swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ^^^
        (pH (V s 20#5) (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) ^^^
          pH (V s 22#5) (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))) ∧
      V s' 1#5 = pML (V s 27#5) (rev64 (e.mem.read (s.R 2#5) 128) ^^^
          swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ^^^
        (pML (V s 21#5) (rev64 (e.mem.read (s.R 2#5 + 32#64) 128)) ^^^
          pMH (V s 21#5) (rev64 (e.mem.read (s.R 2#5 + 16#64) 128))) ∧
      s'.R = s.R ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 16#5, 17#5, 18#5, 23#5,
        24#5, 29#5, 30#5, 31#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_len, subC, BitVec.reduceULE, BitVec.reduceSub, BitVec.reduceBEq] [h_x2]

/-- The reduction of the unreduced products at the end of `gcm_ghash_v8_4x`
and the store of the hash. -/
theorem final_run (base : BitVec 64) (s : State) (e : MemEnv)
    (h_pc : s.PC = base + 0x484#64) (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9)
    (h_out : Covers e.writable (s.R 0#5) 16) :
    ∃ s' e', run base 16 s e = ⟨.Retired, s', e'⟩ ∧ s'.PC = s.R 30#5 ∧
      e'.mem.read (s.R 0#5) 128 =
        rev64 (swap (red (V s 0#5) (V s 2#5) (V s 1#5) (V s 19#5))) ∧
      (∀ a, 16#64 ≤ a - s.R 0#5 → e'.mem a = e.mem a) ∧
      (e.safe → e'.safe) ∧ s'.R = s.R ∧
      ∀ i, i ∉ [0#5, 1#5, 2#5, 17#5, 18#5] → s'.Z i = s.Z i := by
  exec_seg [h_pc, h_lr] [h_out]

end AwsLc.GcmGhashV8
