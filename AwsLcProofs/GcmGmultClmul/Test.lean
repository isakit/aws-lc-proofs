import AwsLcProofs.GcmGmultClmul.Model
import AwsLcProofs.Specs.GHASH

/-!
Runs `gcm_gmult_clmul` on the first block of GHASH in test case 2 of the GCM
specification, with the values of the table that it reads for the hash key.
-/

namespace AwsLc.GcmGmultClmul.Test

open Model GHASH Isakit

def H : BitVec 128 := 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128
def X : BitVec 128 := 0x0388dace60b6a392f328c2b971b2fe78#128

def base : BitVec 64 := 0x402000#64
def ret : BitVec 64 := 0x400800#64

def memory : Memory :=
  let m : Memory := fun _ => 0#8
  let m : Memory := m.write 0x1000#64 128 (bswap X)
  let m : Memory := m.write 0x2000#64 128 (twist H)
  let m : Memory := m.write 0x2020#64 64 (hi (twist H) ^^^ lo (twist H))
  let m : Memory := m.write 0x2028#64 64 0xdeadbeefdeadbeef#64
  let m : Memory := m.write 0x3000#64 64 ret
  m.write (base - 0x1380#64) 128 0x000102030405060708090a0b0c0d0e0f#128

def state : State :=
  { (default : State) with
    RIP := base
    GPR := Isakit.update (Isakit.update (Isakit.update (fun _ => 0#64)
      7#5 0x1000#64) 6#5 0x2000#64) 4#5 0x3000#64 }

def result : Result MemEnv := run base program.length state (.ofMemory memory)

#guard result.outcome == .Retired
#guard result.state.RIP == ret
#guard result.state.GPR 4#5 == 0x3008#64
#guard bswap (result.env.mem.read 0x1000#64 128) == mul X H
#guard bswap (result.env.mem.read 0x1000#64 128) ==
  0x5e2ec746917062882c85b0685353deb7#128

end AwsLc.GcmGmultClmul.Test
