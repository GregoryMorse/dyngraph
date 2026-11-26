module
public import WordHashCommonBackendCPUOptionStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReturnStack
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

attribute [local irreducible] WordHashCommonBackendCPUCoreList.run
def run {T : Type} (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (actual : Live dataWidth × T) : Live dataWidth × T :=
  (WordHashCommonBackendCPUCoreList.run dataWidth base code supported actual.1,actual.2)
def charge {T : Type} (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (actual : Live dataWidth × T) : Nat :=
  (WordHashCommonBackendCPUResume.listProfile dataWidth base code supported actual.1).2
theorem correct_cost {T : Type} (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (actual : Live dataWidth × T)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth actual.1.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base code supported actual).1 input (WordHashCommonBackendOwnedStack.reference base code physical) ∧
      (run dataWidth base code supported actual).2=actual.2 ∧ charge dataWidth base code supported actual≤448*code.length := by
  have result:=WordHashCommonBackendCPUOwnedStack.correct_cost dataWidth base code supported actual.1 view input physical bank control cache owned
  exact ⟨result.1,rfl,result.2⟩
theorem valid_after {T : Type} (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (actual : Live dataWidth × T) (valid : Valid dataWidth actual.1) :
    Valid dataWidth (run dataWidth base code supported actual).1 := WordHashCommonBackendCPUOwnedStack.valid_after dataWidth base code supported actual.1 valid

end DynamicLexBFS.WordHashCommonBackendCPUReturnStack
