import AwsLcProofs.GcmGmultV8.Model
import AwsLcProofs.Specs.GHASH

/-!
Runs `gcm_gmult_v8` on the first block of GHASH in test case 2 of the GCM
specification, with the table that `gcm_init_v8` computes from its hash key.
-/

namespace AwsLc.GcmGmultV8.Test

open Model GHASH Isakit

def H : BitVec 128 := 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128
def X : BitVec 128 := 0x0388dace60b6a392f328c2b971b2fe78#128

def write128 (m : Memory) (a : BitVec 64) (v : BitVec 128) : Memory :=
  (m.write a 64 (v.extractLsb' 0 64)).write (a + 8) 64 (v.extractLsb' 64 64)

def base : BitVec 64 := 0x400000#64
def lr : BitVec 64 := 0x400800#64

def memory : Memory :=
  let m := write128 (fun _ => 0#8) 0x1000#64 (bswap X)
  let m := write128 m 0x2000#64 (swap (twist H))
  let t := twist H
  write128 m 0x2010#64
    (0xdeadbeefdeadbeef#64 ++ (t.extractLsb' 64 64 ^^^ t.extractLsb' 0 64))

def state : State :=
  { (default : State) with
    PC := base,
    R := Isakit.update (Isakit.update (fun _ => 0#64) 0#5 0x1000#64) 1#5 0x2000#64
      |> (Isakit.update · 30#5 lr) }

def result : Result MemEnv := run base program.length state (.ofMemory memory)

#guard result.outcome == .Retired
#guard result.state.PC == lr
#guard bswap (result.env.mem.read 0x1000#64 128) == mul X H
#guard bswap (result.env.mem.read 0x1000#64 128) ==
  0x5e2ec746917062882c85b0685353deb7#128

end AwsLc.GcmGmultV8.Test
