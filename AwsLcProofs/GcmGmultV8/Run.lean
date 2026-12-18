import AwsLcProofs.Memory
import AwsLcProofs.GcmGmultV8.Model
import AwsLcProofs.GcmGmultV8.Program

/-!
The execution of `gcm_gmult_v8` in the model. The environment is a flat memory
that ignores the access descriptors of `Mem`.
-/

namespace AwsLc.GcmGmultV8

open Model

instance memoryEnv : Env Memory where
  Mem_64 m a _ := (m, m.read64 a)
  Mem_set_64 m v a _ := m.write64 a v

theorem mem64 (m : Memory) (a : BitVec 64) (d : S1) :
    Env.Mem_64 m a d = (m, m.read64 a) := rfl

theorem memSet64 (m : Memory) (v a : BitVec 64) (d : S1) :
    Env.Mem_set_64 m v a d = m.write64 a v := rfl

/-- The instruction at offset `o` of the program. -/
def fetch (o : BitVec 64) : Option (BitVec 32) :=
  (program.find? (·.1 = o)).map (·.2)

/-- Runs the instruction at the PC of a program loaded at `base`. -/
def stepi (base : BitVec 64) (s : State) (m : Memory) : Result Memory :=
  match fetch (s.PC - base) with
  | none => ⟨.Undecoded, s, m⟩
  | some w => stepAdvance s m w

/-- Runs `n` instructions, stopping at the first that does not retire. -/
def run (base : BitVec 64) : Nat → State → Memory → Result Memory
  | 0, s, m => ⟨.Retired, s, m⟩
  | n + 1, s, m =>
    match stepi base s m with
    | ⟨.Retired, s', m'⟩ => run base n s' m'
    | r => r

end AwsLc.GcmGmultV8
