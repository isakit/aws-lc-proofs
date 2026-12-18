import AwsLcProofs.GcmInitV8.Insts

/-!
The execution of `gcm_init_v8` from its entry to its return, as the values it
stores, computed by the operations of its instructions.
-/

namespace AwsLc.GcmInitV8

open Model Isakit

/-- The constant of the reduction, 0xc2 in the top byte of each doubleword. -/
def C0 : BitVec 128 := shl2d 57 (bytes16 0xe1#8)

/-- The value of V20 that `gcm_init_v8` computes from the quadword `L` that it
loads from `x1`, before it swaps its doublewords. -/
def twistImpl (L : BitVec 128) : BitVec 128 :=
  let v3 := swap L
  let v18 := ushr2d 63 C0
  let v17 := dup4s 1 L
  let v16 : BitVec 128 := lo C0 ++ hi v18
  let v18 := ushr2d 63 v3
  let v17 := sshr4s 31 v17
  let v18 := v18 &&& v16
  let v3 := shl2d 1 v3
  let v18 := swap v18
  let v16 := v16 &&& v17
  let v3 := v3 ||| v18
  v3 ^^^ v16

/-- One product of `gcm_init_v8`: the operands `A` and `B` with their
doublewords swapped, the operands of the middle product of Karatsuba in the
low doublewords of `KA` and `KB`, and the reduction by `C`. -/
def core (A B KA KB C : BitVec 128) : BitVec 128 :=
  let p0 := Isakit.clmul 128 (hi A) (hi B)
  let p2 := Isakit.clmul 128 (lo A) (lo B)
  let p1 := Isakit.clmul 128 (lo KA) (lo KB)
  let t17 : BitVec 128 := lo p2 ++ hi p0
  let t18 := p0 ^^^ p2
  let q1 := p1 ^^^ t17
  let q1 := q1 ^^^ t18
  let r18 := Isakit.clmul 128 (lo p0) (lo C)
  let v2 : BitVec 128 := hi p2 ++ hi q1
  let v1 : BitVec 128 := lo p0 ++ lo q1
  let v0 := v1 ^^^ r18
  let s18 := swap v0
  let v0 := Isakit.clmul 128 (lo v0) (lo C)
  let s18 := s18 ^^^ v2
  v0 ^^^ s18

/-- The twelve quadwords that `gcm_init_v8` stores for the quadword `L` at
`x1`, with one binding for each value that an instruction computes. -/
def values (L : BitVec 128) : List (BitVec 128) :=
  let x1 := twistImpl L
  let a1 := swap x1
  let k1 := swap a1 ^^^ a1
  let x2 := core a1 a1 k1 k1 C0
  let a2 := swap x2
  let k2 := x2 ^^^ a2
  let e1 : BitVec 128 := lo k2 ++ hi k1
  let x3 := core a1 a2 k1 k2 C0
  let x4 := core a2 a2 k2 k2 C0
  let a3 := swap x3
  let a4 := swap x4
  let k2b := swap a2 ^^^ a2
  let k3 := x3 ^^^ a3
  let k4 := x4 ^^^ a4
  let e4 : BitVec 128 := lo k4 ++ hi k3
  let x5 := core a2 a3 k3 k2b C0
  let x6 := core a3 a3 k3 k3 C0
  let a5 := swap x5
  let a6 := swap x6
  let k5 := x5 ^^^ a5
  let k6 := x6 ^^^ a6
  let e7 : BitVec 128 := lo k6 ++ hi k5
  let x7 := core a2 a5 k5 k2b C0
  let x8 := core a2 a6 k6 k2b C0
  let a7 := swap x7
  let a8 := swap x8
  let k7 := x7 ^^^ a7
  let k8 := x8 ^^^ a8
  let e10 : BitVec 128 := lo k8 ++ hi k7
  [a1, e1, a2, a3, e4, a4, a5, e7, a6, a7, e10, a8]

/-- The quadwords at `a`, `a + 16`, and so on. -/
def readTable (m : Memory) (a : BitVec 64) : Nat → List (BitVec 128)
  | 0 => []
  | n + 1 => m.read a 128 :: readTable m (a + 16#64) n

theorem low128_append (v : BitVec 128) : (0#1920 ++ v).extractLsb' 0 128 = v := by
  bv_decide

theorem sub_add_add (x c d : BitVec 64) : x + d - (x + c) = d - c := by
  bv_decide

theorem read_write_add_add (m : Memory) (x c d v : BitVec 64)
    (h : 8 ≤ (d - c).toNat ∧ 8 ≤ (c - d).toNat) :
    (m.write (x + c) 64 v).read (x + d) 64 = m.read (x + d) 64 := by
  apply Memory.read_write_of_disjoint
  · rw [sub_add_add]; exact h.1
  · rw [sub_add_add]; exact h.2

theorem read_write_add_self (m : Memory) (x c v : BitVec 64)
    (h : 8 ≤ (0#64 - c).toNat ∧ 8 ≤ c.toNat) :
    (m.write (x + c) 64 v).read x 64 = m.read x 64 := by
  have := read_write_add_add m x c 0#64 v (by simpa using h)
  simpa using this

theorem read_write_same64 (m : Memory) (a v : BitVec 64) :
    (m.write a 64 v).read a 64 = v :=
  Memory.read_write_same m a 64 v (by decide) (by decide)

theorem update_update_same {α β : Type} [DecidableEq α] (f : α → β) (i : α)
    (a b : β) : Isakit.update (Isakit.update f i a) i b = Isakit.update f i b := by
  funext j
  simp only [Isakit.update_apply]
  split <;> rfl

theorem write_apply_add (m : Memory) (x c v a : BitVec 64)
    (h : 192 ≤ (a - x).toNat) (hc : c.toNat + 8 ≤ 192) :
    m.write (x + c) 64 v a = m a :=
  Memory.write_apply_of_le (by bv_omega)

theorem write_apply_self (m : Memory) (x v a : BitVec 64)
    (h : 192 ≤ (a - x).toNat) : m.write x 64 v a = m a :=
  Memory.write_apply_of_le (by bv_omega)

set_option maxRecDepth 100000 in
/-- From an entry at `base` with a return address in the lower half of the
address space, `gcm_init_v8` returns with `x0` advanced by 144 and the values
for the quadword at `x1` in the twelve quadwords at `x0`. It writes no other
memory, no other general-purpose register, and no vector register from V8 to
V15. -/
theorem run_eq (base : BitVec 64) (s : State) (m : Memory) (h_pc : s.PC = base)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9) :
    let r := run base program.length s m
    r.outcome = .Retired ∧ r.state.PC = s.R 30#5 ∧
    r.state.R = Isakit.update s.R 0#5 (s.R 0#5 + 144#64) ∧
    readTable r.env (s.R 0#5) 12 = values (m.read (s.R 1#5) 128) ∧
    (∀ a, 192 ≤ (a - s.R 0#5).toNat → r.env a = m a) ∧
    ∀ i ∈ [8#5, 9#5, 10#5, 11#5, 12#5, 13#5, 14#5, 15#5],
      r.state.Z i = s.Z i := by
  subst h_pc
  simp only [run, stepi, stepAdvance, isakit_exec, setV, V,
    Isakit.update_apply, low128_append, BitVec.reduceEq, reduceIte, h_lr,
    reduceCtorEq, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, and_true, true_and]
  refine ⟨?_, ?_, ?_⟩
  · simp only [update_update_same]
  · simp only [readTable, read_128, BitVec.add_assoc, BitVec.reduceAdd]
    simp (disch := decide) only [read_write_add_add, read_write_add_self,
      read_write_same64, hi_append_lo]
    rfl
  · intro a h
    simp (disch := first | decide | assumption) only [write_apply_add,
      write_apply_self]

end AwsLc.GcmInitV8
