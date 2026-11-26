module
public import WordHashCommonBackendCPUProtectedMetadata
public import WordHashCommonBackendOwnedInstall

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUInstall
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

attribute [local irreducible] WordHashCommonBackendCPUProtectedMetadata.run
def run (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (creation : Option Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  match creation,made with
  | some lane,some pair => WordHashCommonBackendCPUProtectedMetadata.run dataWidth base frame pair.1 lane state valid
  | _,_ => (state,frame)
def charge (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (creation : Option Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  match creation,made with
  | some lane,some pair => WordHashCommonBackendCPUProtectedMetadata.charge dataWidth base frame pair.1 lane state valid
  | _,_ => 0
def bound : Nat := WordHashCommonBackendCPUProtectedMetadata.bound


theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (creation : Option Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base frame made creation state valid).1 (input) (WordHashCommonBackendOwnedInstall.reference base frame made creation physical).1 ∧
      (run dataWidth base frame made creation state valid).2=(WordHashCommonBackendOwnedInstall.reference base frame made creation physical).2 ∧ charge dataWidth base frame made creation state valid≤bound := by
  cases creation with
  | none => cases made <;> exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.zero_le _⟩
  | some lane => cases made with
    | none => exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.zero_le _⟩
    | some pair => exact WordHashCommonBackendCPUProtectedMetadata.correct_cost dataWidth base frame pair.1 lane state valid view input physical bank control cache owned

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (frame : Frame dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (creation : Option Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base frame made creation state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ (input) (WordHashCommonBackendOwnedInstall.reference base frame made creation physical).1
    (correct_cost dataWidth base frame made creation state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUInstall
