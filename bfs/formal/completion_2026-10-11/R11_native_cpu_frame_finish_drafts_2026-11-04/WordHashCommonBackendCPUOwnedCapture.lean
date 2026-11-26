module
public import WordHashCommonBackendCPUOwnedCopiesRuntime

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedCapture
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

def plan (source : Source) : Operand := .current (.register (WordHashCommonBackendIncomingBuild.location source))

def run (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedCopiesRuntime.run dataWidth
    (WordHashCommonBackendCPUInputRuntime.run dataWidth plan WordHashCommonBackendIngress.sources state valid)

def profile (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth × Nat :=
  (run dataWidth state valid,(WordHashCommonBackendCPUInputRuntime.profile dataWidth plan WordHashCommonBackendIngress.sources state).2+
    (WordHashCommonBackendCPUOwnedCopiesRuntime.profile dataWidth
      (WordHashCommonBackendCPUInputRuntime.run dataWidth plan WordHashCommonBackendIngress.sources state valid)).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem correct_cost (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (run dataWidth state valid) (WordHashCommonBackendIncomingBuild.input physical.core) physical ∧
      (profile dataWidth state valid).2≤1624 := by
  have actual:=WordHashCommonBackendCPUInputRuntime.profile_correct_cost dataWidth plan WordHashCommonBackendIngress.sources
    state logical input physical bank control cache owned
  rw [WordHashCommonBackendCPUInputRuntime.erasure] at actual
  have values:=WordHashCommonBackendOwnedInput.initialized_values dataWidth plan logical input physical control cache owned
  have incoming : WordHashCommonBackendIngress.InputRep
      (WordHashCommonBackendOwnedInput.produce dataWidth plan logical).1.current.control.bank.bank
      (WordHashCommonBackendIncomingBuild.input physical.core) := by
    intro source
    exact (values.2.2.2.1 source).trans (congrArg
      (WordHashCommonRAM.data (WordHashCommonROMLayout.layout dataWidth WordHashCommonROMLayout.budget))
      (WordHashCommonBackendIncomingBuild.read_input physical.core source).symm)
  have copied:=WordHashCommonBackendCPUOwnedCopiesRuntime.correct_cost dataWidth
    (WordHashCommonBackendCPUInputRuntime.run dataWidth plan WordHashCommonBackendIngress.sources state valid)
    (WordHashCommonBackendOwnedInput.produce dataWidth plan logical).1
    (WordHashCommonBackendIncomingBuild.input physical.core) physical actual.1 actual.2.1 actual.2.2.1 incoming
  have first : (WordHashCommonBackendCPUInputRuntime.profile dataWidth plan WordHashCommonBackendIngress.sources state).2≤1392:=actual.2.2.2.2
  have second:=copied.2
  exact ⟨copied.1,by change _+_≤1624;omega⟩

theorem valid_after (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth state valid) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth state ⟨logical,bank,cache,input,physical,control,owned⟩ logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ _ _ actual.1

end DynamicLexBFS.WordHashCommonBackendCPUOwnedCapture
