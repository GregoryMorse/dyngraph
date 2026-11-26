module
public import WordHashCommonBackendCPUOwnedEraseUnlink
public import WordHashCommonBackendOwnedStack

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedStack
open WordHashLookupPacket (Word)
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

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUCoreList.run dataWidth base code supported state) input
      (WordHashCommonBackendOwnedStack.reference base code physical) ∧
      (WordHashCommonBackendCPUResume.listProfile dataWidth base code supported state).2≤448*code.length := by
  obtain ⟨following,b,c,k,s,bounded⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base code supported state logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,bounded⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (WordHashCommonBackendCPUCoreList.run dataWidth base code supported state) := by
  obtain ⟨logical,bank,cache,input,physical,control,owned⟩:=valid
  have actual:=correct_cost dataWidth base code supported state logical input physical bank control cache owned
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _ actual.1

theorem typed (dataWidth : Nat) (base : Word dataWidth) (code : List WordHashInteriorUnlinkCost.Instruction)
    (supported : WordHashPhysicalStack.codeOnly code) (state : Live dataWidth) (depth : Word dataWidth)
    (initial : WordHashCommonBackendCPUDepthFields.Typed dataWidth state.val depth) :
    WordHashCommonBackendCPUDepthFields.Typed dataWidth (WordHashCommonBackendCPUCoreList.run dataWidth base code supported state).val depth := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  obtain ⟨following,b,_,_,s,_⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base code supported state logical reference bank core cache
  exact WordHashCommonBackendCPUUnlinkDepthFrame.typed dataWidth _ _ logical following depth bank b s initial

end DynamicLexBFS.WordHashCommonBackendCPUOwnedStack
