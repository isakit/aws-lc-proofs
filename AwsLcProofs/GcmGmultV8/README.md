# gcm_gmult_v8

| | |
|---|---|
| Function | `gcm_gmult_v8` |
| Instructions | 27 |
| Source | `crypto/fipsmodule/ghashv8-armx.S` |
| Theorem | [`gcm_gmult_v8_correct`](Correct.lean#L25) |
| Specification | [`GHASH.mul`](../Specs/GHASH.lean#L28) |
| Hand-written Lean | 303 lines |
| Shared Lean | 272 lines |
| Generated model | [884 lines](Model.lean) |
| isakit library | 395 lines |
| Machine | NVIDIA GB10 |
| Generation time | 1.3 s |
| Check time | 17 s |
| Check memory | 2.4 GB |

## Assembly

```
0x00  4c407c11  ld1    {v17.2d}, [x0]
0x04  4f07e433  movi   v19.16b, #0xe1
0x08  4c40ac34  ld1    {v20.2d, v21.2d}, [x1]
0x0c  6e144294  ext    v20.16b, v20.16b, v20.16b, #8
0x10  4f795673  shl    v19.2d, v19.2d, #57
0x14  4e200a31  rev64  v17.16b, v17.16b
0x18  6e114223  ext    v3.16b, v17.16b, v17.16b, #8
0x1c  0ee3e280  pmull  v0.1q, v20.1d, v3.1d
0x20  6e231e31  eor    v17.16b, v17.16b, v3.16b
0x24  4ee3e282  pmull2 v2.1q, v20.2d, v3.2d
0x28  0ef1e2a1  pmull  v1.1q, v21.1d, v17.1d
0x2c  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x30  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x34  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x38  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x3c  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x40  6e084422  mov    v2.d[0], v1.d[1]
0x44  6e180401  mov    v1.d[1], v0.d[0]
0x48  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x4c  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x50  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x54  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x58  6e321c00  eor    v0.16b, v0.16b, v18.16b
0x5c  4e200800  rev64  v0.16b, v0.16b
0x60  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x64  4c007c00  st1    {v0.2d}, [x0]
0x68  d65f03c0  ret
```

## Theorem

```lean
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
      r.state.Z i = s.Z i
```

## Specification

```lean
def R : BitVec 128 := 0xe1#128 <<< 120

def vstep (v : BitVec 128) : BitVec 128 :=
  if v.getLsbD 0 then (v >>> 1) ^^^ R else v >>> 1

def mulStep (X : BitVec 128) (zv : BitVec 128 × BitVec 128) (i : Nat) :
    BitVec 128 × BitVec 128 :=
  (if X.getLsbD (127 - i) then zv.1 ^^^ zv.2 else zv.1, vstep zv.2)

def mul (X Y : BitVec 128) : BitVec 128 :=
  ((List.range 128).foldl (mulStep X) (0#128, Y)).1

def twist (H : BitVec 128) : BitVec 128 :=
  (H <<< 1) ^^^ (if H.getLsbD 127 then 0xc2000000000000000000000000000001#128
    else 0#128)
```
