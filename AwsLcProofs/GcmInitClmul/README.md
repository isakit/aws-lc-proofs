# gcm_init_clmul

| | |
|---|---|
| Function | `gcm_init_clmul` |
| Architecture | x86-64 |
| Instructions | 133 |
| Source | `crypto/fipsmodule/ghash-x86_64.S` |
| Theorem | [`gcm_init_clmul_correct`](Correct.lean#L59) |
| Corollary | [`gcm_gmult_clmul_of_table`](Correct.lean#L95) |
| Specification | [`GHASH.clmulTable`](../Specs/HTable.lean#L41) |
| Hand-written Lean | 376 lines |
| Shared Lean | 383 lines |
| Generated model | [4519 lines](Model.lean) |
| Generated instruction lemmas | [358 lines](Insts.lean) |
| isakit library | 395 lines |
| Machine | NVIDIA GB10 |
| Generation time | 5.0 s |
| Check time | 64 s |
| Check memory | 1.9 GB |

## Assembly

```
0x000  f30f1efa          endbr64
0x004  f30f6f16          movdqu     (%rsi), %xmm2
0x008  660f70d24e        pshufd     $0x4e, %xmm2, %xmm2
0x00d  660f70e2ff        pshufd     $0xff, %xmm2, %xmm4
0x012  660f6fda          movdqa     %xmm2, %xmm3
0x016  660f73f201        psllq      $0x1, %xmm2
0x01b  660fefed          pxor       %xmm5, %xmm5
0x01f  660f73d33f        psrlq      $0x3f, %xmm3
0x024  660f66ec          pcmpgtd    %xmm4, %xmm5
0x028  660f73fb08        pslldq     $0x8, %xmm3
0x02d  660febd3          por        %xmm3, %xmm2
0x031  660fdb2db7eeffff  pand       -0x1149(%rip), %xmm5
0x039  660fefd5          pxor       %xmm5, %xmm2
0x03d  660f70f24e        pshufd     $0x4e, %xmm2, %xmm6
0x042  660f6fc2          movdqa     %xmm2, %xmm0
0x046  660feff2          pxor       %xmm2, %xmm6
0x04a  660f6fc8          movdqa     %xmm0, %xmm1
0x04e  660f70d84e        pshufd     $0x4e, %xmm0, %xmm3
0x053  660fefd8          pxor       %xmm0, %xmm3
0x057  660f3a44c200      pclmulqdq  $0x0, %xmm2, %xmm0
0x05d  660f3a44ca11      pclmulqdq  $0x11, %xmm2, %xmm1
0x063  660f3a44de00      pclmulqdq  $0x0, %xmm6, %xmm3
0x069  660fefd8          pxor       %xmm0, %xmm3
0x06d  660fefd9          pxor       %xmm1, %xmm3
0x071  660f6fe3          movdqa     %xmm3, %xmm4
0x075  660f73db08        psrldq     $0x8, %xmm3
0x07a  660f73fc08        pslldq     $0x8, %xmm4
0x07f  660fefcb          pxor       %xmm3, %xmm1
0x083  660fefc4          pxor       %xmm4, %xmm0
0x087  660f6fe0          movdqa     %xmm0, %xmm4
0x08b  660f6fd8          movdqa     %xmm0, %xmm3
0x08f  660f73f005        psllq      $0x5, %xmm0
0x094  660fefd8          pxor       %xmm0, %xmm3
0x098  660f73f001        psllq      $0x1, %xmm0
0x09d  660fefc3          pxor       %xmm3, %xmm0
0x0a1  660f73f039        psllq      $0x39, %xmm0
0x0a6  660f6fd8          movdqa     %xmm0, %xmm3
0x0aa  660f73f808        pslldq     $0x8, %xmm0
0x0af  660f73db08        psrldq     $0x8, %xmm3
0x0b4  660fefc4          pxor       %xmm4, %xmm0
0x0b8  660fefcb          pxor       %xmm3, %xmm1
0x0bc  660f6fe0          movdqa     %xmm0, %xmm4
0x0c0  660f73d001        psrlq      $0x1, %xmm0
0x0c5  660fefcc          pxor       %xmm4, %xmm1
0x0c9  660fefe0          pxor       %xmm0, %xmm4
0x0cd  660f73d005        psrlq      $0x5, %xmm0
0x0d2  660fefc4          pxor       %xmm4, %xmm0
0x0d6  660f73d001        psrlq      $0x1, %xmm0
0x0db  660fefc1          pxor       %xmm1, %xmm0
0x0df  660f70da4e        pshufd     $0x4e, %xmm2, %xmm3
0x0e4  660f70e04e        pshufd     $0x4e, %xmm0, %xmm4
0x0e9  660fefda          pxor       %xmm2, %xmm3
0x0ed  f30f7f17          movdqu     %xmm2, (%rdi)
0x0f1  660fefe0          pxor       %xmm0, %xmm4
0x0f5  f30f7f4710        movdqu     %xmm0, 0x10(%rdi)
0x0fa  660f3a0fe308      palignr    $0x8, %xmm3, %xmm4
0x100  f30f7f6720        movdqu     %xmm4, 0x20(%rdi)
0x105  660f6fc8          movdqa     %xmm0, %xmm1
0x109  660f70d84e        pshufd     $0x4e, %xmm0, %xmm3
0x10e  660fefd8          pxor       %xmm0, %xmm3
0x112  660f3a44c200      pclmulqdq  $0x0, %xmm2, %xmm0
0x118  660f3a44ca11      pclmulqdq  $0x11, %xmm2, %xmm1
0x11e  660f3a44de00      pclmulqdq  $0x0, %xmm6, %xmm3
0x124  660fefd8          pxor       %xmm0, %xmm3
0x128  660fefd9          pxor       %xmm1, %xmm3
0x12c  660f6fe3          movdqa     %xmm3, %xmm4
0x130  660f73db08        psrldq     $0x8, %xmm3
0x135  660f73fc08        pslldq     $0x8, %xmm4
0x13a  660fefcb          pxor       %xmm3, %xmm1
0x13e  660fefc4          pxor       %xmm4, %xmm0
0x142  660f6fe0          movdqa     %xmm0, %xmm4
0x146  660f6fd8          movdqa     %xmm0, %xmm3
0x14a  660f73f005        psllq      $0x5, %xmm0
0x14f  660fefd8          pxor       %xmm0, %xmm3
0x153  660f73f001        psllq      $0x1, %xmm0
0x158  660fefc3          pxor       %xmm3, %xmm0
0x15c  660f73f039        psllq      $0x39, %xmm0
0x161  660f6fd8          movdqa     %xmm0, %xmm3
0x165  660f73f808        pslldq     $0x8, %xmm0
0x16a  660f73db08        psrldq     $0x8, %xmm3
0x16f  660fefc4          pxor       %xmm4, %xmm0
0x173  660fefcb          pxor       %xmm3, %xmm1
0x177  660f6fe0          movdqa     %xmm0, %xmm4
0x17b  660f73d001        psrlq      $0x1, %xmm0
0x180  660fefcc          pxor       %xmm4, %xmm1
0x184  660fefe0          pxor       %xmm0, %xmm4
0x188  660f73d005        psrlq      $0x5, %xmm0
0x18d  660fefc4          pxor       %xmm4, %xmm0
0x191  660f73d001        psrlq      $0x1, %xmm0
0x196  660fefc1          pxor       %xmm1, %xmm0
0x19a  660f6fe8          movdqa     %xmm0, %xmm5
0x19e  660f6fc8          movdqa     %xmm0, %xmm1
0x1a2  660f70d84e        pshufd     $0x4e, %xmm0, %xmm3
0x1a7  660fefd8          pxor       %xmm0, %xmm3
0x1ab  660f3a44c200      pclmulqdq  $0x0, %xmm2, %xmm0
0x1b1  660f3a44ca11      pclmulqdq  $0x11, %xmm2, %xmm1
0x1b7  660f3a44de00      pclmulqdq  $0x0, %xmm6, %xmm3
0x1bd  660fefd8          pxor       %xmm0, %xmm3
0x1c1  660fefd9          pxor       %xmm1, %xmm3
0x1c5  660f6fe3          movdqa     %xmm3, %xmm4
0x1c9  660f73db08        psrldq     $0x8, %xmm3
0x1ce  660f73fc08        pslldq     $0x8, %xmm4
0x1d3  660fefcb          pxor       %xmm3, %xmm1
0x1d7  660fefc4          pxor       %xmm4, %xmm0
0x1db  660f6fe0          movdqa     %xmm0, %xmm4
0x1df  660f6fd8          movdqa     %xmm0, %xmm3
0x1e3  660f73f005        psllq      $0x5, %xmm0
0x1e8  660fefd8          pxor       %xmm0, %xmm3
0x1ec  660f73f001        psllq      $0x1, %xmm0
0x1f1  660fefc3          pxor       %xmm3, %xmm0
0x1f5  660f73f039        psllq      $0x39, %xmm0
0x1fa  660f6fd8          movdqa     %xmm0, %xmm3
0x1fe  660f73f808        pslldq     $0x8, %xmm0
0x203  660f73db08        psrldq     $0x8, %xmm3
0x208  660fefc4          pxor       %xmm4, %xmm0
0x20c  660fefcb          pxor       %xmm3, %xmm1
0x210  660f6fe0          movdqa     %xmm0, %xmm4
0x214  660f73d001        psrlq      $0x1, %xmm0
0x219  660fefcc          pxor       %xmm4, %xmm1
0x21d  660fefe0          pxor       %xmm0, %xmm4
0x221  660f73d005        psrlq      $0x5, %xmm0
0x226  660fefc4          pxor       %xmm4, %xmm0
0x22a  660f73d001        psrlq      $0x1, %xmm0
0x22f  660fefc1          pxor       %xmm1, %xmm0
0x233  660f70dd4e        pshufd     $0x4e, %xmm5, %xmm3
0x238  660f70e04e        pshufd     $0x4e, %xmm0, %xmm4
0x23d  660fefdd          pxor       %xmm5, %xmm3
0x241  f30f7f6f30        movdqu     %xmm5, 0x30(%rdi)
0x246  660fefe0          pxor       %xmm0, %xmm4
0x24a  f30f7f4740        movdqu     %xmm0, 0x40(%rdi)
0x24f  660f3a0fe308      palignr    $0x8, %xmm3, %xmm4
0x255  f30f7f6750        movdqu     %xmm4, 0x50(%rdi)
0x25a  f3c3              rep        retq
```

## Theorem

```lean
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
    ∀ i, (r.state.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384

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
      mul (bswap (e.mem.read (s.GPR 7#5) 128)) H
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

def clmulTable (H : BitVec 128) : List (BitVec 128) :=
  match (powers H).map twist with
  | t1 :: t2 :: t3 :: t4 :: _ =>
    [t1, t2, kar t2 ++ kar t1, t3, t4, kar t4 ++ kar t3]
  | _ => []
```
