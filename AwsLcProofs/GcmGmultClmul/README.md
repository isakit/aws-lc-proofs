# gcm_gmult_clmul

| | |
|---|---|
| Function | `gcm_gmult_clmul` |
| Architecture | x86-64 |
| Instructions | 42 |
| Source | `crypto/fipsmodule/ghash-x86_64.S` |
| Theorem | [`gcm_gmult_clmul_correct`](Correct.lean#L32) |
| Specification | [`GHASH.mul`](../Specs/GHASH.lean#L28) |
| Hand-written Lean | 164 lines |
| Shared Lean | 287 lines |
| Generated model | [3580 lines](Model.lean) |
| Generated instruction lemmas | [261 lines](Insts.lean) |
| isakit library | 395 lines |
| Machine | NVIDIA GB10 |
| Generation time | 4.6 s |
| Check time | 65 s |
| Check memory | 1.8 GB |

## Assembly

```
0x00  f30f1efa          endbr64
0x04  f30f6f07          movdqu     (%rdi), %xmm0
0x08  660f6f2d70ecffff  movdqa     -0x1390(%rip), %xmm5
0x10  f30f6f16          movdqu     (%rsi), %xmm2
0x14  f30f6f6620        movdqu     0x20(%rsi), %xmm4
0x19  660f3800c5        pshufb     %xmm5, %xmm0
0x1e  660f6fc8          movdqa     %xmm0, %xmm1
0x22  660f70d84e        pshufd     $0x4e, %xmm0, %xmm3
0x27  660fefd8          pxor       %xmm0, %xmm3
0x2b  660f3a44c200      pclmulqdq  $0x0, %xmm2, %xmm0
0x31  660f3a44ca11      pclmulqdq  $0x11, %xmm2, %xmm1
0x37  660f3a44dc00      pclmulqdq  $0x0, %xmm4, %xmm3
0x3d  660fefd8          pxor       %xmm0, %xmm3
0x41  660fefd9          pxor       %xmm1, %xmm3
0x45  660f6fe3          movdqa     %xmm3, %xmm4
0x49  660f73db08        psrldq     $0x8, %xmm3
0x4e  660f73fc08        pslldq     $0x8, %xmm4
0x53  660fefcb          pxor       %xmm3, %xmm1
0x57  660fefc4          pxor       %xmm4, %xmm0
0x5b  660f6fe0          movdqa     %xmm0, %xmm4
0x5f  660f6fd8          movdqa     %xmm0, %xmm3
0x63  660f73f005        psllq      $0x5, %xmm0
0x68  660fefd8          pxor       %xmm0, %xmm3
0x6c  660f73f001        psllq      $0x1, %xmm0
0x71  660fefc3          pxor       %xmm3, %xmm0
0x75  660f73f039        psllq      $0x39, %xmm0
0x7a  660f6fd8          movdqa     %xmm0, %xmm3
0x7e  660f73f808        pslldq     $0x8, %xmm0
0x83  660f73db08        psrldq     $0x8, %xmm3
0x88  660fefc4          pxor       %xmm4, %xmm0
0x8c  660fefcb          pxor       %xmm3, %xmm1
0x90  660f6fe0          movdqa     %xmm0, %xmm4
0x94  660f73d001        psrlq      $0x1, %xmm0
0x99  660fefcc          pxor       %xmm4, %xmm1
0x9d  660fefe0          pxor       %xmm0, %xmm4
0xa1  660f73d005        psrlq      $0x5, %xmm0
0xa6  660fefc4          pxor       %xmm4, %xmm0
0xaa  660f73d001        psrlq      $0x1, %xmm0
0xaf  660fefc1          pxor       %xmm1, %xmm0
0xb3  660f3800c5        pshufb     %xmm5, %xmm0
0xb8  f30f7f07          movdqu     %xmm0, (%rdi)
0xbc  f3c3              rep        retq
```

## Theorem

```lean
theorem gcm_gmult_clmul_correct (base : BitVec 64) (s : State) (e : MemEnv)
    (H : BitVec 128) (h_pc : s.RIP = base) (h_running : Running s)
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
    (h_table0 : e.mem.read (s.GPR 6#5) 128 = twist H)
    (h_table2 : e.mem.read (s.GPR 6#5 + 32#64) 64 = hi (twist H) ^^^ lo (twist H)) :
    let r := run base program.length s e
    r.outcome = .Retired ∧ r.state.RIP = e.mem.read (s.GPR 4#5) 64 ∧
    r.state.GPR = Isakit.update s.GPR 4#5 (s.GPR 4#5 + 8#64) ∧
    bswap (r.env.mem.read (s.GPR 7#5) 128) =
      mul (bswap (e.mem.read (s.GPR 7#5) 128)) H ∧
    (∀ a, 16#64 ≤ a - s.GPR 7#5 → r.env.mem a = e.mem a) ∧ r.env.safe ∧
    r.state.RFLAGS = s.RFLAGS &&& ~~~0x10000#64 ∧
    (∀ i, i ∉ [0#5, 1#5, 2#5, 3#5, 4#5, 5#5] → r.state.ZMM i = s.ZMM i) ∧
    ∀ i, (r.state.ZMM i).extractLsb' 128 384 = (s.ZMM i).extractLsb' 128 384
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
