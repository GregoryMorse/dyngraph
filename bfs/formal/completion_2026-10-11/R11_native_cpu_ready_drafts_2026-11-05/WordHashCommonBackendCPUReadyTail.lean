module
public import WordHashCommonBackendCPUInstall
public import WordHashCommonBackendOwnedReadyTail

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReadyTail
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

attribute [local irreducible] WordHashCommonBackendCPUInstall.run
def run (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth)) (creation : Option Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  match prepared with
  | none => (state,none)
  | some next =>
    let installed:=WordHashCommonBackendCPUInstall.run dataWidth base next made creation state valid
    (installed.1,some installed.2)
def charge (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth)) (creation : Option Bool) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  match prepared with
  | none => 0
  | some next => WordHashCommonBackendCPUInstall.charge dataWidth base next made creation state valid
def bound : Nat := WordHashCommonBackendCPUInstall.bound


theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth)) (creation : Option Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth base made prepared creation state valid).1 (input) (WordHashCommonBackendOwnedReadyTail.reference base made prepared creation physical).1 ∧
      (run dataWidth base made prepared creation state valid).2=(WordHashCommonBackendOwnedReadyTail.reference base made prepared creation physical).2 ∧ charge dataWidth base made prepared creation state valid≤bound := by
  cases prepared with
  | none => exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.zero_le _⟩
  | some next =>
    have result:=WordHashCommonBackendCPUInstall.correct_cost dataWidth base next made creation state valid view input physical bank control cache owned
    exact ⟨result.1,congrArg some result.2.1,result.2.2⟩

theorem valid_after (dataWidth : Nat) (base : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (prepared : Option (Frame dataWidth)) (creation : Option Bool)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base made prepared creation state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ (input) (WordHashCommonBackendOwnedReadyTail.reference base made prepared creation physical).1
    (correct_cost dataWidth base made prepared creation state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUReadyTail
