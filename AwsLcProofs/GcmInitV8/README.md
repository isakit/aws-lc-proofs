# gcm_init_v8

| | |
|---|---|
| Function | `gcm_init_v8` |
| Instructions | 152 |
| Source | `crypto/fipsmodule/ghashv8-armx.S` |
| Theorem | [`gcm_init_v8_correct`](Correct.lean#L20) |
| Corollary | [`gcm_gmult_v8_of_table`](Correct.lean#L41) |
| Specification | [`GHASH.htable`](../Specs/HTable.lean#L29) |
| Hand-written Lean | 247 lines |
| Shared Lean | 299 lines |
| Generated model | [2022 lines](Model.lean) |
| Generated instruction lemmas | [451 lines](Insts.lean) |
| isakit library | 395 lines |
| Machine | NVIDIA GB10 |
| Generation time | 1.3 s |
| Check time | 30 s |
| Check memory | 2.4 GB |

## Assembly

```
0x000  4c407c31  ld1    {v17.2d}, [x1]
0x004  4f07e433  movi   v19.16b, #0xe1
0x008  4f795673  shl    v19.2d, v19.2d, #57
0x00c  6e114223  ext    v3.16b, v17.16b, v17.16b, #8
0x010  6f410672  ushr   v18.2d, v19.2d, #63
0x014  4e0c0631  dup    v17.4s, v17.s[1]
0x018  6e134250  ext    v16.16b, v18.16b, v19.16b, #8
0x01c  6f410472  ushr   v18.2d, v3.2d, #63
0x020  4f210631  sshr   v17.4s, v17.4s, #31
0x024  4e301e52  and    v18.16b, v18.16b, v16.16b
0x028  4f415463  shl    v3.2d, v3.2d, #1
0x02c  6e124252  ext    v18.16b, v18.16b, v18.16b, #8
0x030  4e311e10  and    v16.16b, v16.16b, v17.16b
0x034  4eb21c63  orr    v3.16b, v3.16b, v18.16b
0x038  6e301c74  eor    v20.16b, v3.16b, v16.16b
0x03c  6e144294  ext    v20.16b, v20.16b, v20.16b, #8
0x040  4c9f7c14  st1    {v20.2d}, [x0], #16
0x044  6e144290  ext    v16.16b, v20.16b, v20.16b, #8
0x048  4ef4e280  pmull2 v0.1q, v20.2d, v20.2d
0x04c  6e341e10  eor    v16.16b, v16.16b, v20.16b
0x050  0ef4e282  pmull  v2.1q, v20.1d, v20.1d
0x054  0ef0e201  pmull  v1.1q, v16.1d, v16.1d
0x058  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x05c  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x060  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x064  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x068  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x06c  6e084422  mov    v2.d[0], v1.d[1]
0x070  6e180401  mov    v1.d[1], v0.d[0]
0x074  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x078  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x07c  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x080  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x084  6e321c11  eor    v17.16b, v0.16b, v18.16b
0x088  6e114236  ext    v22.16b, v17.16b, v17.16b, #8
0x08c  6e361e31  eor    v17.16b, v17.16b, v22.16b
0x090  6e114215  ext    v21.16b, v16.16b, v17.16b, #8
0x094  4c9f7c15  st1    {v21.2d}, [x0], #16
0x098  4c9f7c16  st1    {v22.2d}, [x0], #16
0x09c  4ef6e280  pmull2 v0.1q, v20.2d, v22.2d
0x0a0  4ef6e2c5  pmull2 v5.1q, v22.2d, v22.2d
0x0a4  0ef6e282  pmull  v2.1q, v20.1d, v22.1d
0x0a8  0ef6e2c7  pmull  v7.1q, v22.1d, v22.1d
0x0ac  0ef1e201  pmull  v1.1q, v16.1d, v17.1d
0x0b0  0ef1e226  pmull  v6.1q, v17.1d, v17.1d
0x0b4  6e024010  ext    v16.16b, v0.16b, v2.16b, #8
0x0b8  6e0740b1  ext    v17.16b, v5.16b, v7.16b, #8
0x0bc  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x0c0  6e301c21  eor    v1.16b, v1.16b, v16.16b
0x0c4  6e271ca4  eor    v4.16b, v5.16b, v7.16b
0x0c8  6e311cc6  eor    v6.16b, v6.16b, v17.16b
0x0cc  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x0d0  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x0d4  6e241cc6  eor    v6.16b, v6.16b, v4.16b
0x0d8  0ef3e0a4  pmull  v4.1q, v5.1d, v19.1d
0x0dc  6e084422  mov    v2.d[0], v1.d[1]
0x0e0  6e0844c7  mov    v7.d[0], v6.d[1]
0x0e4  6e180401  mov    v1.d[1], v0.d[0]
0x0e8  6e1804a6  mov    v6.d[1], v5.d[0]
0x0ec  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x0f0  6e241cc5  eor    v5.16b, v6.16b, v4.16b
0x0f4  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x0f8  6e0540a4  ext    v4.16b, v5.16b, v5.16b, #8
0x0fc  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x100  0ef3e0a5  pmull  v5.1q, v5.1d, v19.1d
0x104  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x108  6e271c84  eor    v4.16b, v4.16b, v7.16b
0x10c  6e321c10  eor    v16.16b, v0.16b, v18.16b
0x110  6e241cb1  eor    v17.16b, v5.16b, v4.16b
0x114  6e104217  ext    v23.16b, v16.16b, v16.16b, #8
0x118  6e114239  ext    v25.16b, v17.16b, v17.16b, #8
0x11c  6e1642d2  ext    v18.16b, v22.16b, v22.16b, #8
0x120  6e371e10  eor    v16.16b, v16.16b, v23.16b
0x124  6e391e31  eor    v17.16b, v17.16b, v25.16b
0x128  6e361e52  eor    v18.16b, v18.16b, v22.16b
0x12c  6e114218  ext    v24.16b, v16.16b, v17.16b, #8
0x130  4c9f6c17  st1    {v23.2d, v24.2d, v25.2d}, [x0], #48
0x134  4ef7e2c0  pmull2 v0.1q, v22.2d, v23.2d
0x138  4ef7e2e5  pmull2 v5.1q, v23.2d, v23.2d
0x13c  0ef7e2c2  pmull  v2.1q, v22.1d, v23.1d
0x140  0ef7e2e7  pmull  v7.1q, v23.1d, v23.1d
0x144  0ef2e201  pmull  v1.1q, v16.1d, v18.1d
0x148  0ef0e206  pmull  v6.1q, v16.1d, v16.1d
0x14c  6e024010  ext    v16.16b, v0.16b, v2.16b, #8
0x150  6e0740b1  ext    v17.16b, v5.16b, v7.16b, #8
0x154  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x158  6e301c21  eor    v1.16b, v1.16b, v16.16b
0x15c  6e271ca4  eor    v4.16b, v5.16b, v7.16b
0x160  6e311cc6  eor    v6.16b, v6.16b, v17.16b
0x164  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x168  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x16c  6e241cc6  eor    v6.16b, v6.16b, v4.16b
0x170  0ef3e0a4  pmull  v4.1q, v5.1d, v19.1d
0x174  6e084422  mov    v2.d[0], v1.d[1]
0x178  6e0844c7  mov    v7.d[0], v6.d[1]
0x17c  6e180401  mov    v1.d[1], v0.d[0]
0x180  6e1804a6  mov    v6.d[1], v5.d[0]
0x184  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x188  6e241cc5  eor    v5.16b, v6.16b, v4.16b
0x18c  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x190  6e0540a4  ext    v4.16b, v5.16b, v5.16b, #8
0x194  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x198  0ef3e0a5  pmull  v5.1q, v5.1d, v19.1d
0x19c  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x1a0  6e271c84  eor    v4.16b, v4.16b, v7.16b
0x1a4  6e321c10  eor    v16.16b, v0.16b, v18.16b
0x1a8  6e241cb1  eor    v17.16b, v5.16b, v4.16b
0x1ac  6e10421a  ext    v26.16b, v16.16b, v16.16b, #8
0x1b0  6e11423c  ext    v28.16b, v17.16b, v17.16b, #8
0x1b4  6e1642d2  ext    v18.16b, v22.16b, v22.16b, #8
0x1b8  6e3a1e10  eor    v16.16b, v16.16b, v26.16b
0x1bc  6e3c1e31  eor    v17.16b, v17.16b, v28.16b
0x1c0  6e361e52  eor    v18.16b, v18.16b, v22.16b
0x1c4  6e11421b  ext    v27.16b, v16.16b, v17.16b, #8
0x1c8  4c9f6c1a  st1    {v26.2d, v27.2d, v28.2d}, [x0], #48
0x1cc  4efae2c0  pmull2 v0.1q, v22.2d, v26.2d
0x1d0  4efce2c5  pmull2 v5.1q, v22.2d, v28.2d
0x1d4  0efae2c2  pmull  v2.1q, v22.1d, v26.1d
0x1d8  0efce2c7  pmull  v7.1q, v22.1d, v28.1d
0x1dc  0ef2e201  pmull  v1.1q, v16.1d, v18.1d
0x1e0  0ef2e226  pmull  v6.1q, v17.1d, v18.1d
0x1e4  6e024010  ext    v16.16b, v0.16b, v2.16b, #8
0x1e8  6e0740b1  ext    v17.16b, v5.16b, v7.16b, #8
0x1ec  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x1f0  6e301c21  eor    v1.16b, v1.16b, v16.16b
0x1f4  6e271ca4  eor    v4.16b, v5.16b, v7.16b
0x1f8  6e311cc6  eor    v6.16b, v6.16b, v17.16b
0x1fc  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x200  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x204  6e241cc6  eor    v6.16b, v6.16b, v4.16b
0x208  0ef3e0a4  pmull  v4.1q, v5.1d, v19.1d
0x20c  6e084422  mov    v2.d[0], v1.d[1]
0x210  6e0844c7  mov    v7.d[0], v6.d[1]
0x214  6e180401  mov    v1.d[1], v0.d[0]
0x218  6e1804a6  mov    v6.d[1], v5.d[0]
0x21c  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x220  6e241cc5  eor    v5.16b, v6.16b, v4.16b
0x224  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x228  6e0540a4  ext    v4.16b, v5.16b, v5.16b, #8
0x22c  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x230  0ef3e0a5  pmull  v5.1q, v5.1d, v19.1d
0x234  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x238  6e271c84  eor    v4.16b, v4.16b, v7.16b
0x23c  6e321c10  eor    v16.16b, v0.16b, v18.16b
0x240  6e241cb1  eor    v17.16b, v5.16b, v4.16b
0x244  6e10421d  ext    v29.16b, v16.16b, v16.16b, #8
0x248  6e11423f  ext    v31.16b, v17.16b, v17.16b, #8
0x24c  6e3d1e10  eor    v16.16b, v16.16b, v29.16b
0x250  6e3f1e31  eor    v17.16b, v17.16b, v31.16b
0x254  6e11421e  ext    v30.16b, v16.16b, v17.16b, #8
0x258  4c006c1d  st1    {v29.2d, v30.2d, v31.2d}, [x0]
0x25c  d65f03c0  ret
```

## Theorem

```lean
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
      r.state.Z i = s.Z i

theorem gcm_gmult_v8_of_table (base : BitVec 64) (s : GcmGmultV8.Model.State)
    (e : MemEnv) (H : BitVec 128) (h_pc : s.PC = base)
    (h_lr : (s.R 30#5).extractLsb' 55 9 = 0#9) (h_safe : e.safe)
    (h_read_block : Covers e.readable (s.R 0#5) 16)
    (h_read_table : Covers e.readable (s.R 1#5) 32)
    (h_write_block : Covers e.writable (s.R 0#5) 16)
    (h_table : readTable e.mem (s.R 1#5) 12 = htable H) :
    let r := GcmGmultV8.Model.run base GcmGmultV8.Model.program.length s e
    bswap (r.env.mem.read (s.R 0#5) 128) =
      mul (bswap (e.mem.read (s.R 0#5) 128)) H
```

## Specification

```lean
def powers (H : BitVec 128) : List (BitVec 128) :=
  let p1 := H
  let p2 := mul p1 p1
  let p3 := mul p2 p1
  let p4 := mul p2 p2
  let p5 := mul p3 p2
  let p6 := mul p3 p3
  let p7 := mul p5 p2
  let p8 := mul p6 p2
  [p1, p2, p3, p4, p5, p6, p7, p8]

def htable (H : BitVec 128) : List (BitVec 128) :=
  match (powers H).map twist with
  | [t1, t2, t3, t4, t5, t6, t7, t8] =>
    [swap t1, kar t2 ++ kar t1, swap t2,
     swap t3, kar t4 ++ kar t3, swap t4,
     swap t5, kar t6 ++ kar t5, swap t6,
     swap t7, kar t8 ++ kar t7, swap t8]
  | _ => []
```
