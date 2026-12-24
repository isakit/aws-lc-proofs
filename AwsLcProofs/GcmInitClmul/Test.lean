import AwsLcProofs.GcmInitClmul.Model
import AwsLcProofs.Memory
import AwsLcProofs.Specs.HTable

/-!
Runs `gcm_init_clmul` on the hash key of test case 2 of the GCM specification.
-/

namespace AwsLc.GcmInitClmul.Test

open Model GHASH Isakit

def H : BitVec 128 := 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128

def base : BitVec 64 := 0x402000#64
def ret : BitVec 64 := 0x400800#64

def memory : Memory :=
  let m : Memory := fun _ => 0#8
  let m : Memory := m.write 0x1000#64 128 (swap H)
  let m : Memory := m.write 0x3000#64 64 ret
  m.write (base - 0x1110#64) 128 0xc2000000000000000000000000000001#128

def state : State :=
  { (default : State) with
    RIP := base
    GPR := Isakit.update (Isakit.update (Isakit.update (fun _ => 0#64)
      7#5 0x2000#64) 6#5 0x1000#64) 4#5 0x3000#64 }

def result : Result MemEnv := run base program.length state (.ofMemory memory)

#guard result.outcome == .Retired
#guard result.state.RIP == ret
#guard result.state.GPR 4#5 == 0x3008#64
#guard readTable result.env.mem 0x2000#64 6 == clmulTable H

end AwsLc.GcmInitClmul.Test
