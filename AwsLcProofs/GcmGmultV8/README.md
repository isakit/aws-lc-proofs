# gcm_gmult_v8

| | |
|---|---|
| Function | `gcm_gmult_v8` |
| Instructions | 27 |
| Source | `crypto/fipsmodule/ghashv8-armx.S` |
| Theorem | [`gcm_gmult_v8_correct`](Correct.lean#L24) |
| Specification | [`GHASH.mul`](../Specs/GHASH.lean#L28) |
| Hand-written Lean | 303 lines |
| Shared Lean | 272 lines |
| Generated model | 884 lines |
| isakit library | 292 lines |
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
