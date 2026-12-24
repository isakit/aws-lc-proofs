import AwsLcProofs.GcmGhashV8.Correct

/-!
Runs `gcm_ghash_v8` on the blocks of GHASH in test case 2 of the GCM
specification, and on one to twelve blocks of other values, with the table
that `gcm_init_v8` computes from the hash key.
-/

namespace AwsLc.GcmGhashV8.Test

open Model GHASH Isakit

def H : BitVec 128 := 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128
def C : BitVec 128 := 0x0388dace60b6a392f328c2b971b2fe78#128
def L : BitVec 128 := 0x80#128

def write128 (m : Memory) (a : BitVec 64) (v : BitVec 128) : Memory :=
  (m.write a 64 (v.extractLsb' 0 64)).write (a + 8) 64 (v.extractLsb' 64 64)

def writeTable (m : Memory) (a : BitVec 64) : List (BitVec 128) → Memory
  | [] => m
  | v :: vs => writeTable (write128 m a v) (a + 16#64) vs

def base : BitVec 64 := 0x400000#64
def lr : BitVec 64 := 0x400800#64

def state (len : BitVec 64) : State :=
  { (default : State) with
    PC := base,
    R := Isakit.update (Isakit.update (Isakit.update (Isakit.update (fun _ => 0#64)
      0#5 0x1000#64) 1#5 0x2000#64) 2#5 0x3000#64) 3#5 len
      |> (Isakit.update · 30#5 lr) }

/-- The hash zero, the table, and the ciphertext and lengths blocks of test
case 2. -/
def memory : Memory :=
  let m := writeTable (fun _ => 0#8) 0x2000#64 (htable H)
  writeTable m 0x3000#64 [bswap C, bswap L]

def result : Result MemEnv := run base (steps 2) (state 32#64) (.ofMemory memory)

#guard result.outcome == .Retired
#guard result.state.PC == lr
#guard bswap (result.env.mem.read 0x1000#64 128) == 0xf38cbb1ad69223dcc3457ae5b6b0f885#128

/-- The table, and other values in the rest of memory. -/
def memory' : Memory :=
  writeTable (fun a => a.extractLsb' 0 8 ^^^ a.extractLsb' 8 8 ^^^ 0x5a#8) 0x2000#64
    (htable H)

def check (n : Nat) : Bool :=
  let r := run base (steps n) (state (BitVec.ofNat 64 (16 * n)))
    (MemEnv.ofMemory memory')
  r.outcome == .Retired && r.state.PC == lr &&
    bswap (r.env.mem.read 0x1000#64 128) ==
      ghash H (bswap (memory'.read 0x1000#64 128)) (blocks memory' 0x3000#64 n)

#guard (List.range 12).all (fun i => check (i + 1))

end AwsLc.GcmGhashV8.Test
