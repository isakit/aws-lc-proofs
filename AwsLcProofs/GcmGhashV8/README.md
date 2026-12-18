# gcm_ghash_v8

| | |
|---|---|
| Function | `gcm_ghash_v8`, with `gcm_ghash_v8_4x` |
| Source | `crypto/fipsmodule/ghashv8-armx.S` |
| AWS-LC revision | `d4138ba56e985b8795789808f4cc12aa3e52ad35` |
| Assembled with | `clang --target=aarch64-linux-gnu -c` |
| Instructions | 304 (1216 bytes) |
| Theorem | `AwsLc.GcmGhashV8.gcm_ghash_v8_correct` in `Correct.lean` |
| Specification | `AwsLc.GHASH.ghash` in `Specs/GHASH.lean` |
| isakit revision | `b49bf6361791f31455907418635f38e9e14b852e` |

## Assembly

```
gcm_ghash_v8:
0x000  f101007f  cmp    x3, #0x40
0x004  54000b62  b.hs   0x170
0x008  4c407c00  ld1    {v0.2d}, [x0]
0x00c  f1008063  subs   x3, x3, #0x20
0x010  d280020c  mov    x12, #0x10
0x014  4cdfac34  ld1    {v20.2d, v21.2d}, [x1], #32
0x018  6e144294  ext    v20.16b, v20.16b, v20.16b, #8
0x01c  4f07e433  movi   v19.16b, #0xe1
0x020  4c407c36  ld1    {v22.2d}, [x1]
0x024  6e1642d6  ext    v22.16b, v22.16b, v22.16b, #8
0x028  9a8c03ec  csel   x12, xzr, x12, eq
0x02c  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x030  4cdf7c50  ld1    {v16.2d}, [x2], #16
0x034  4f795673  shl    v19.2d, v19.2d, #57
0x038  4e200a10  rev64  v16.16b, v16.16b
0x03c  4e200800  rev64  v0.16b, v0.16b
0x040  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x044  54000663  b.lo   0x110
0x048  4ccc7c51  ld1    {v17.2d}, [x2], x12
0x04c  4e200a31  rev64  v17.16b, v17.16b
0x050  6e114227  ext    v7.16b, v17.16b, v17.16b, #8
0x054  6e201c63  eor    v3.16b, v3.16b, v0.16b
0x058  0ee7e284  pmull  v4.1q, v20.1d, v7.1d
0x05c  6e271e31  eor    v17.16b, v17.16b, v7.16b
0x060  4ee7e286  pmull2 v6.1q, v20.2d, v7.2d
0x064  14000003  b      0x070
0x068  d503201f  nop
0x06c  d503201f  nop
0x070  6e034072  ext    v18.16b, v3.16b, v3.16b, #8
0x074  f1008063  subs   x3, x3, #0x20
0x078  0ee3e2c0  pmull  v0.1q, v22.1d, v3.1d
0x07c  9a8c33ec  csel   x12, xzr, x12, cc
0x080  0ef1e2a5  pmull  v5.1q, v21.1d, v17.1d
0x084  6e231e52  eor    v18.16b, v18.16b, v3.16b
0x088  4ee3e2c2  pmull2 v2.1q, v22.2d, v3.2d
0x08c  6e241c00  eor    v0.16b, v0.16b, v4.16b
0x090  4ef2e2a1  pmull2 v1.1q, v21.2d, v18.2d
0x094  4ccc7c50  ld1    {v16.2d}, [x2], x12
0x098  6e261c42  eor    v2.16b, v2.16b, v6.16b
0x09c  9a8c03ec  csel   x12, xzr, x12, eq
0x0a0  6e251c21  eor    v1.16b, v1.16b, v5.16b
0x0a4  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x0a8  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x0ac  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x0b0  4ccc7c51  ld1    {v17.2d}, [x2], x12
0x0b4  4e200a10  rev64  v16.16b, v16.16b
0x0b8  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x0bc  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x0c0  4e200a31  rev64  v17.16b, v17.16b
0x0c4  6e084422  mov    v2.d[0], v1.d[1]
0x0c8  6e180401  mov    v1.d[1], v0.d[0]
0x0cc  6e114227  ext    v7.16b, v17.16b, v17.16b, #8
0x0d0  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x0d4  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x0d8  0ee7e284  pmull  v4.1q, v20.1d, v7.1d
0x0dc  6e221c63  eor    v3.16b, v3.16b, v2.16b
0x0e0  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x0e4  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x0e8  6e321c63  eor    v3.16b, v3.16b, v18.16b
0x0ec  6e271e31  eor    v17.16b, v17.16b, v7.16b
0x0f0  6e201c63  eor    v3.16b, v3.16b, v0.16b
0x0f4  4ee7e286  pmull2 v6.1q, v20.2d, v7.2d
0x0f8  54fffbc2  b.hs   0x070
0x0fc  6e321c42  eor    v2.16b, v2.16b, v18.16b
0x100  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x104  b1008063  adds   x3, x3, #0x20
0x108  6e221c00  eor    v0.16b, v0.16b, v2.16b
0x10c  54000280  b.eq   0x15c
0x110  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x114  6e201c63  eor    v3.16b, v3.16b, v0.16b
0x118  6e321e11  eor    v17.16b, v16.16b, v18.16b
0x11c  0ee3e280  pmull  v0.1q, v20.1d, v3.1d
0x120  6e231e31  eor    v17.16b, v17.16b, v3.16b
0x124  4ee3e282  pmull2 v2.1q, v20.2d, v3.2d
0x128  0ef1e2a1  pmull  v1.1q, v21.1d, v17.1d
0x12c  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x130  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x134  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x138  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x13c  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x140  6e084422  mov    v2.d[0], v1.d[1]
0x144  6e180401  mov    v1.d[1], v0.d[0]
0x148  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x14c  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x150  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x154  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x158  6e321c00  eor    v0.16b, v0.16b, v18.16b
0x15c  4e200800  rev64  v0.16b, v0.16b
0x160  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x164  4c007c00  st1    {v0.2d}, [x0]
0x168  d65f03c0  ret
gcm_ghash_v8_4x:
0x170  4c407c00  ld1    {v0.2d}, [x0]
0x174  4cdf6c34  ld1    {v20.2d, v21.2d, v22.2d}, [x1], #48
0x178  6e144294  ext    v20.16b, v20.16b, v20.16b, #8
0x17c  6e1642d6  ext    v22.16b, v22.16b, v22.16b, #8
0x180  4f07e433  movi   v19.16b, #0xe1
0x184  4c406c3a  ld1    {v26.2d, v27.2d, v28.2d}, [x1]
0x188  6e1a435a  ext    v26.16b, v26.16b, v26.16b, #8
0x18c  6e1c439c  ext    v28.16b, v28.16b, v28.16b, #8
0x190  4f795673  shl    v19.2d, v19.2d, #57
0x194  4cdf2c44  ld1    {v4.2d, v5.2d, v6.2d, v7.2d}, [x2], #64
0x198  4e200800  rev64  v0.16b, v0.16b
0x19c  4e2008a5  rev64  v5.16b, v5.16b
0x1a0  4e2008c6  rev64  v6.16b, v6.16b
0x1a4  4e2008e7  rev64  v7.16b, v7.16b
0x1a8  4e200884  rev64  v4.16b, v4.16b
0x1ac  6e0740f9  ext    v25.16b, v7.16b, v7.16b, #8
0x1b0  6e0640d8  ext    v24.16b, v6.16b, v6.16b, #8
0x1b4  6e0540b7  ext    v23.16b, v5.16b, v5.16b, #8
0x1b8  0ef9e29d  pmull  v29.1q, v20.1d, v25.1d
0x1bc  6e391ce7  eor    v7.16b, v7.16b, v25.16b
0x1c0  4ef9e29f  pmull2 v31.1q, v20.2d, v25.2d
0x1c4  0ee7e2be  pmull  v30.1q, v21.1d, v7.1d
0x1c8  0ef8e2d0  pmull  v16.1q, v22.1d, v24.1d
0x1cc  6e381cc6  eor    v6.16b, v6.16b, v24.16b
0x1d0  4ef8e2d8  pmull2 v24.1q, v22.2d, v24.2d
0x1d4  4ee6e2a6  pmull2 v6.1q, v21.2d, v6.2d
0x1d8  6e301fbd  eor    v29.16b, v29.16b, v16.16b
0x1dc  6e381fff  eor    v31.16b, v31.16b, v24.16b
0x1e0  6e261fde  eor    v30.16b, v30.16b, v6.16b
0x1e4  0ef7e347  pmull  v7.1q, v26.1d, v23.1d
0x1e8  6e371ca5  eor    v5.16b, v5.16b, v23.16b
0x1ec  4ef7e357  pmull2 v23.1q, v26.2d, v23.2d
0x1f0  0ee5e365  pmull  v5.1q, v27.1d, v5.1d
0x1f4  6e271fbd  eor    v29.16b, v29.16b, v7.16b
0x1f8  6e371fff  eor    v31.16b, v31.16b, v23.16b
0x1fc  6e251fde  eor    v30.16b, v30.16b, v5.16b
0x200  f1020063  subs   x3, x3, #0x80
0x204  540006a3  b.lo   0x2d8
0x208  14000002  b      0x210
0x20c  d503201f  nop
0x210  6e201c90  eor    v16.16b, v4.16b, v0.16b
0x214  4cdf2c44  ld1    {v4.2d, v5.2d, v6.2d, v7.2d}, [x2], #64
0x218  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x21c  4e2008a5  rev64  v5.16b, v5.16b
0x220  4e2008c6  rev64  v6.16b, v6.16b
0x224  4e2008e7  rev64  v7.16b, v7.16b
0x228  4e200884  rev64  v4.16b, v4.16b
0x22c  0ee3e380  pmull  v0.1q, v28.1d, v3.1d
0x230  6e231e10  eor    v16.16b, v16.16b, v3.16b
0x234  4ee3e382  pmull2 v2.1q, v28.2d, v3.2d
0x238  6e0740f9  ext    v25.16b, v7.16b, v7.16b, #8
0x23c  4ef0e361  pmull2 v1.1q, v27.2d, v16.2d
0x240  6e3d1c00  eor    v0.16b, v0.16b, v29.16b
0x244  6e3f1c42  eor    v2.16b, v2.16b, v31.16b
0x248  6e0640d8  ext    v24.16b, v6.16b, v6.16b, #8
0x24c  6e3e1c21  eor    v1.16b, v1.16b, v30.16b
0x250  6e0540b7  ext    v23.16b, v5.16b, v5.16b, #8
0x254  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x258  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x25c  0ef9e29d  pmull  v29.1q, v20.1d, v25.1d
0x260  6e391ce7  eor    v7.16b, v7.16b, v25.16b
0x264  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x268  4ef9e29f  pmull2 v31.1q, v20.2d, v25.2d
0x26c  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x270  0ee7e2be  pmull  v30.1q, v21.1d, v7.1d
0x274  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x278  6e084422  mov    v2.d[0], v1.d[1]
0x27c  6e180401  mov    v1.d[1], v0.d[0]
0x280  0ef8e2d0  pmull  v16.1q, v22.1d, v24.1d
0x284  6e381cc6  eor    v6.16b, v6.16b, v24.16b
0x288  4ef8e2d8  pmull2 v24.1q, v22.2d, v24.2d
0x28c  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x290  4ee6e2a6  pmull2 v6.1q, v21.2d, v6.2d
0x294  6e301fbd  eor    v29.16b, v29.16b, v16.16b
0x298  6e381fff  eor    v31.16b, v31.16b, v24.16b
0x29c  6e261fde  eor    v30.16b, v30.16b, v6.16b
0x2a0  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x2a4  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x2a8  0ef7e347  pmull  v7.1q, v26.1d, v23.1d
0x2ac  6e371ca5  eor    v5.16b, v5.16b, v23.16b
0x2b0  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x2b4  4ef7e357  pmull2 v23.1q, v26.2d, v23.2d
0x2b8  0ee5e365  pmull  v5.1q, v27.1d, v5.1d
0x2bc  6e321c00  eor    v0.16b, v0.16b, v18.16b
0x2c0  6e271fbd  eor    v29.16b, v29.16b, v7.16b
0x2c4  6e371fff  eor    v31.16b, v31.16b, v23.16b
0x2c8  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x2cc  6e251fde  eor    v30.16b, v30.16b, v5.16b
0x2d0  f1010063  subs   x3, x3, #0x40
0x2d4  54fff9e2  b.hs   0x210
0x2d8  6e201c90  eor    v16.16b, v4.16b, v0.16b
0x2dc  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x2e0  0ee3e380  pmull  v0.1q, v28.1d, v3.1d
0x2e4  6e231e10  eor    v16.16b, v16.16b, v3.16b
0x2e8  4ee3e382  pmull2 v2.1q, v28.2d, v3.2d
0x2ec  4ef0e361  pmull2 v1.1q, v27.2d, v16.2d
0x2f0  6e3d1c00  eor    v0.16b, v0.16b, v29.16b
0x2f4  6e3f1c42  eor    v2.16b, v2.16b, v31.16b
0x2f8  6e3e1c21  eor    v1.16b, v1.16b, v30.16b
0x2fc  b1010063  adds   x3, x3, #0x40
0x300  54000c20  b.eq   0x484
0x304  f100807f  cmp    x3, #0x20
0x308  54000943  b.lo   0x430
0x30c  54000520  b.eq   0x3b0
0x310  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x314  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x318  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x31c  4c406c44  ld1    {v4.2d, v5.2d, v6.2d}, [x2]
0x320  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x324  4e2008a5  rev64  v5.16b, v5.16b
0x328  4e2008c6  rev64  v6.16b, v6.16b
0x32c  4e200884  rev64  v4.16b, v4.16b
0x330  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x334  6e084422  mov    v2.d[0], v1.d[1]
0x338  6e180401  mov    v1.d[1], v0.d[0]
0x33c  6e0640d8  ext    v24.16b, v6.16b, v6.16b, #8
0x340  6e0540b7  ext    v23.16b, v5.16b, v5.16b, #8
0x344  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x348  0ef8e29d  pmull  v29.1q, v20.1d, v24.1d
0x34c  6e381cc6  eor    v6.16b, v6.16b, v24.16b
0x350  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x354  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x358  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x35c  4ef8e29f  pmull2 v31.1q, v20.2d, v24.2d
0x360  0ee6e2be  pmull  v30.1q, v21.1d, v6.1d
0x364  6e321c00  eor    v0.16b, v0.16b, v18.16b
0x368  0ef7e2c7  pmull  v7.1q, v22.1d, v23.1d
0x36c  6e371ca5  eor    v5.16b, v5.16b, v23.16b
0x370  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x374  4ef7e2d7  pmull2 v23.1q, v22.2d, v23.2d
0x378  6e201c90  eor    v16.16b, v4.16b, v0.16b
0x37c  4ee5e2a5  pmull2 v5.1q, v21.2d, v5.2d
0x380  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x384  6e271fbd  eor    v29.16b, v29.16b, v7.16b
0x388  6e371fff  eor    v31.16b, v31.16b, v23.16b
0x38c  6e251fde  eor    v30.16b, v30.16b, v5.16b
0x390  0ee3e340  pmull  v0.1q, v26.1d, v3.1d
0x394  6e231e10  eor    v16.16b, v16.16b, v3.16b
0x398  4ee3e342  pmull2 v2.1q, v26.2d, v3.2d
0x39c  0ef0e361  pmull  v1.1q, v27.1d, v16.1d
0x3a0  6e3d1c00  eor    v0.16b, v0.16b, v29.16b
0x3a4  6e3f1c42  eor    v2.16b, v2.16b, v31.16b
0x3a8  6e3e1c21  eor    v1.16b, v1.16b, v30.16b
0x3ac  14000036  b      0x484
0x3b0  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x3b4  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x3b8  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x3bc  4c40ac44  ld1    {v4.2d, v5.2d}, [x2]
0x3c0  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x3c4  4e2008a5  rev64  v5.16b, v5.16b
0x3c8  4e200884  rev64  v4.16b, v4.16b
0x3cc  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x3d0  6e084422  mov    v2.d[0], v1.d[1]
0x3d4  6e180401  mov    v1.d[1], v0.d[0]
0x3d8  6e0540b7  ext    v23.16b, v5.16b, v5.16b, #8
0x3dc  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x3e0  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x3e4  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x3e8  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x3ec  6e321c00  eor    v0.16b, v0.16b, v18.16b
0x3f0  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x3f4  0ef7e29d  pmull  v29.1q, v20.1d, v23.1d
0x3f8  6e371ca5  eor    v5.16b, v5.16b, v23.16b
0x3fc  6e201c90  eor    v16.16b, v4.16b, v0.16b
0x400  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x404  4ef7e29f  pmull2 v31.1q, v20.2d, v23.2d
0x408  0ee5e2be  pmull  v30.1q, v21.1d, v5.1d
0x40c  0ee3e2c0  pmull  v0.1q, v22.1d, v3.1d
0x410  6e231e10  eor    v16.16b, v16.16b, v3.16b
0x414  4ee3e2c2  pmull2 v2.1q, v22.2d, v3.2d
0x418  4ef0e2a1  pmull2 v1.1q, v21.2d, v16.2d
0x41c  6e3d1c00  eor    v0.16b, v0.16b, v29.16b
0x420  6e3f1c42  eor    v2.16b, v2.16b, v31.16b
0x424  6e3e1c21  eor    v1.16b, v1.16b, v30.16b
0x428  14000017  b      0x484
0x42c  d503201f  nop
0x430  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x434  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x438  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x43c  4c407c44  ld1    {v4.2d}, [x2]
0x440  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x444  4e200884  rev64  v4.16b, v4.16b
0x448  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x44c  6e084422  mov    v2.d[0], v1.d[1]
0x450  6e180401  mov    v1.d[1], v0.d[0]
0x454  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x458  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x45c  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x460  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x464  6e321c00  eor    v0.16b, v0.16b, v18.16b
0x468  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x46c  6e201c90  eor    v16.16b, v4.16b, v0.16b
0x470  6e104203  ext    v3.16b, v16.16b, v16.16b, #8
0x474  0ee3e280  pmull  v0.1q, v20.1d, v3.1d
0x478  6e231e10  eor    v16.16b, v16.16b, v3.16b
0x47c  4ee3e282  pmull2 v2.1q, v20.2d, v3.2d
0x480  0ef0e2a1  pmull  v1.1q, v21.1d, v16.1d
0x484  6e024011  ext    v17.16b, v0.16b, v2.16b, #8
0x488  6e221c12  eor    v18.16b, v0.16b, v2.16b
0x48c  6e311c21  eor    v1.16b, v1.16b, v17.16b
0x490  6e321c21  eor    v1.16b, v1.16b, v18.16b
0x494  0ef3e012  pmull  v18.1q, v0.1d, v19.1d
0x498  6e084422  mov    v2.d[0], v1.d[1]
0x49c  6e180401  mov    v1.d[1], v0.d[0]
0x4a0  6e321c20  eor    v0.16b, v1.16b, v18.16b
0x4a4  6e004012  ext    v18.16b, v0.16b, v0.16b, #8
0x4a8  0ef3e000  pmull  v0.1q, v0.1d, v19.1d
0x4ac  6e221e52  eor    v18.16b, v18.16b, v2.16b
0x4b0  6e321c00  eor    v0.16b, v0.16b, v18.16b
0x4b4  6e004000  ext    v0.16b, v0.16b, v0.16b, #8
0x4b8  4e200800  rev64  v0.16b, v0.16b
0x4bc  4c007c00  st1    {v0.2d}, [x0]
0x4c0  d65f03c0  ret
```

## Lines of Lean

Lines exclude blank lines and comments.

### Hand-written

| File | Lines |
|---|---|
| `GcmGhashV8/Exec.lean` | 250 |
| `GcmGhashV8/Algebra.lean` | 128 |
| `GcmGhashV8/Correct.lean` | 407 |
| `GcmGhashV8/Test.lean` | 36 |
| `Specs/GHASH.lean` (shared) | 31 |
| `Specs/GHASHLinear.lean` (shared) | 81 |
| `Specs/GHASHAssoc.lean` (shared) | 37 |
| `Specs/HTable.lean` (shared) | 22 |
| `Simd.lean` (shared) | 24 |
| `Bits.lean` (shared) | 55 |
| `Linear.lean` (shared) | 49 |
| `Memory.lean` (shared) | 32 |
| **Total** | **1152** |

### Isakit library

| File | Lines |
|---|---|
| `Isakit/Memory.lean` | 125 |
| `Isakit/Clmul.lean` | 69 |
| `Isakit/Basic.lean` | 18 |
| `Isakit/Exec.lean` | 28 |
| `Isakit/Attr.lean` | 2 |
| `Isakit.lean` | 7 |
| `Isakit/Tape.lean` (checks only) | 43 |
| **Total** | **292** |

### Generated by `tools/insts.py`

| File | Lines |
|---|---|
| `GcmGhashV8/Insts.lean` (131 instruction lemmas) | 607 |

### Generated by isakit (`GcmGhashV8/Model.lean`)

| Part | Lines |
|---|---|
| Types, `State`, `Env`, `Result` | 179 |
| 131 roots | 1588 |
| of which 37 PMULL roots | 296 |
| `step`, `stepAdvance` | 141 |
| `memoryEnv` | 7 |
| `program`, `fetch`, `stepi`, `run`, `isakit_exec` lemmas | 917 |
| 10 checks against the static IR | 580 |
| **Total** | **3412** |

## Time

NVIDIA GB10 (ASUS Ascent GX10, 10 Cortex-X925 and 10 Cortex-A725 cores), Lean 4.29.0.

| Step | Time |
|---|---|
| `tools/gen.sh` (isakit and `tools/insts.py`) | 1.4 s |
| `GcmGhashV8/Model.lean` | 15 s |
| `GcmGhashV8/Insts.lean` | 4.0 s |
| `GcmGhashV8/Exec.lean` | 26 s |
| `GcmGhashV8/Algebra.lean` | 8.4 s |
| `GcmGhashV8/Correct.lean` | 5.5 s |
| `GcmGhashV8/Test.lean` | 0.9 s |
| `Specs/GHASHAssoc.lean` | 2.6 s |
| Clean `lake build` of the repository, wall clock | 65 s |
| Clean `lake build` of the repository, CPU | 195 s |
| Clean `lake build` of the repository, peak memory | 2.7 GB |
