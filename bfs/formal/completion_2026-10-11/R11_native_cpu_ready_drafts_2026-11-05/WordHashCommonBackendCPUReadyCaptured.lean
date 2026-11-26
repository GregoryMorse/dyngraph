module
public import WordHashCommonBackendCPUReady
public import WordHashCommonBackendCPUInitialCapture
public import WordHashCommonBackendOwnedReadyCaptured

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReadyCaptured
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

attribute [local irreducible] WordHashCommonBackendCPUInitialCapture.run WordHashCommonBackendCPUReady.run
def captured (dataWidth : Nat) (state : Live dataWidth) := WordHashCommonBackendCPUInitialCapture.run dataWidth state
def run (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReady.run dataWidth base limit made (captured dataWidth state) (WordHashCommonBackendCPUInitialCapture.valid_after dataWidth state valid)
def charge (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  (WordHashCommonBackendCPUInitialCapture.profile dataWidth state).2+
    WordHashCommonBackendCPUReady.charge dataWidth base limit made (captured dataWidth state) (WordHashCommonBackendCPUInitialCapture.valid_after dataWidth state valid)
def bound : Nat := 840+WordHashCommonBackendCPUReady.bound


theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth))
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base limit made state valid).1 (WordHashCommonBackendOwnedReadyCaptured.captureInput input physical) (WordHashCommonBackendOwnedReadyCaptured.reference base limit made input physical).1 ∧
      (run dataWidth base limit made state valid).2=(WordHashCommonBackendOwnedReadyCaptured.reference base limit made input physical).2 ∧ charge dataWidth base limit made state valid≤bound := by
  have hc:=WordHashCommonBackendCPUInitialCapture.correct_cost dataWidth state view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=hc.1
  have hr:=WordHashCommonBackendCPUReady.correct_cost dataWidth base limit made (captured dataWidth state) (WordHashCommonBackendCPUInitialCapture.valid_after dataWidth state valid)
    middle (WordHashCommonBackendOwnedReadyCaptured.captureInput input physical) physical b c k o hword
  exact ⟨hr.1,hr.2.1,Nat.add_le_add hc.2 hr.2.2⟩

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth))
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Valid dataWidth (run dataWidth base limit made state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ (WordHashCommonBackendOwnedReadyCaptured.captureInput input physical) (WordHashCommonBackendOwnedReadyCaptured.reference base limit made input physical).1
    (correct_cost dataWidth base limit made state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned hword).1

end DynamicLexBFS.WordHashCommonBackendCPUReadyCaptured
