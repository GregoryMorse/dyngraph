module
public import WordHashCommonBackendCPUFramePreparation
public import WordHashCommonBackendCPUReadyResume
public import WordHashCommonBackendOwnedReady

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReady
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

attribute [local irreducible] WordHashCommonBackendCPUFramePreparation.run WordHashCommonBackendCPUReadyResume.run
def prepared (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUFramePreparation.run dataWidth base limit (made.map Prod.snd) state valid
def run (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReadyResume.run dataWidth base made (prepared dataWidth base limit made state valid).2 (prepared dataWidth base limit made state valid).1
    (WordHashCommonBackendCPUFramePreparation.valid_after dataWidth base limit (made.map Prod.snd) state valid)
def charge (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUFramePreparation.charge dataWidth base limit (made.map Prod.snd) state valid+
    WordHashCommonBackendCPUReadyResume.charge dataWidth base made (prepared dataWidth base limit made state valid).2 (prepared dataWidth base limit made state valid).1
      (WordHashCommonBackendCPUFramePreparation.valid_after dataWidth base limit (made.map Prod.snd) state valid)
def bound : Nat := WordHashCommonBackendCPUFramePreparation.bound+WordHashCommonBackendCPUReadyResume.bound


theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth))
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base limit made state valid).1 (input) (WordHashCommonBackendOwnedReady.reference base limit made input physical).1 ∧
      (run dataWidth base limit made state valid).2=(WordHashCommonBackendOwnedReady.reference base limit made input physical).2 ∧ charge dataWidth base limit made state valid≤bound := by
  have hp:=WordHashCommonBackendCPUFramePreparation.correct_cost dataWidth base limit (made.map Prod.snd) state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=hp.1
  have hr:=WordHashCommonBackendCPUReadyResume.correct_cost dataWidth base made (prepared dataWidth base limit made state valid).2 (prepared dataWidth base limit made state valid).1
    (WordHashCommonBackendCPUFramePreparation.valid_after dataWidth base limit (made.map Prod.snd) state valid)
    middle input (WordHashCommonBackendOwnedPreparation.reference base limit (made.map Prod.snd) input physical).1 b c k o hword
  have option : (prepared dataWidth base limit made state valid).2=(WordHashCommonBackendOwnedPreparation.reference base limit (made.map Prod.snd) input physical).2 := hp.2.1
  have same : WordHashCommonBackendOwnedReadyResume.reference base made (prepared dataWidth base limit made state valid).2
      (WordHashCommonBackendOwnedPreparation.reference base limit (made.map Prod.snd) input physical).1=WordHashCommonBackendOwnedReady.reference base limit made input physical := by rw [option];rfl
  rw [same] at hr
  exact ⟨hr.1,hr.2.1,Nat.add_le_add hp.2.2 hr.2.2⟩

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (made : Option (WordHashResidentProducer.Made dataWidth))
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Valid dataWidth (run dataWidth base limit made state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ (input) (WordHashCommonBackendOwnedReady.reference base limit made input physical).1
    (correct_cost dataWidth base limit made state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned hword).1

end DynamicLexBFS.WordHashCommonBackendCPUReady
