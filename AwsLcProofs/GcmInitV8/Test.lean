import AwsLcProofs.GcmInitV8.Exec
import AwsLcProofs.Specs.HTable

/-!
Runs `gcm_init_v8` on the hash key of test case 2 of the GCM specification.
-/

namespace AwsLc.GcmInitV8.Test

open Model GHASH Isakit

def H : BitVec 128 := 0x66e94bd4ef8a2c3b884cfa59ca342b2e#128

def base : BitVec 64 := 0x400000#64
def lr : BitVec 64 := 0x400800#64

def memory : Memory := Memory.write (fun _ => 0#8) 0x2000#64 128 (swap H)

def state : State :=
  { (default : State) with
    PC := base,
    R := Isakit.update (Isakit.update (fun _ => 0#64) 0#5 0x1000#64) 1#5 0x2000#64
      |> (Isakit.update · 30#5 lr) }

def result : Result MemEnv := run base program.length state (.ofMemory memory)

#guard result.outcome == .Retired
#guard result.state.PC == lr
#guard result.state.R 0#5 == 0x1090#64
#guard readTable result.env.mem 0x1000#64 12 == htable H
#guard (readTable result.env.mem 0x1000#64 1).head! ==
  0x1099f4b39468565ccdd297a9df145877#128

end AwsLc.GcmInitV8.Test
