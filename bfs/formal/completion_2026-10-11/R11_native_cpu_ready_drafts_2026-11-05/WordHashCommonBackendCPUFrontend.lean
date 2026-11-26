module
public import WordHashCommonBackendCPUProducerStart
public import WordHashCommonBackendCPUReadyCaptured
public import WordHashCommonBackendOwnedFrontend

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUFrontend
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

attribute [local irreducible] WordHashCommonBackendCPUProducerStart.run WordHashCommonBackendCPUReadyCaptured.run
def produced (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUProducerStart.run dataWidth base limit frame scratch raw state valid
def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUReadyCaptured.run dataWidth base limit (produced dataWidth base limit frame scratch raw state valid).2 (produced dataWidth base limit frame scratch raw state valid).1
    (WordHashCommonBackendCPUProducerStart.valid_after dataWidth base limit frame scratch raw state valid)
def charge (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUProducerStart.charge dataWidth base limit frame scratch raw state valid+
    WordHashCommonBackendCPUReadyCaptured.charge dataWidth base limit (produced dataWidth base limit frame scratch raw state valid).2 (produced dataWidth base limit frame scratch raw state valid).1
      (WordHashCommonBackendCPUProducerStart.valid_after dataWidth base limit frame scratch raw state valid)
def bound : Nat := WordHashCommonBackendCPUProducerStart.bound+WordHashCommonBackendCPUReadyCaptured.bound


theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base limit frame scratch raw state valid).1 (WordHashCommonBackendOwnedFrontend.outputInput base limit frame scratch raw physical) (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).1 ∧
      (run dataWidth base limit frame scratch raw state valid).2=(WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).2 ∧ charge dataWidth base limit frame scratch raw state valid≤bound := by
  have hp:=WordHashCommonBackendCPUProducerStart.correct_cost dataWidth base limit frame scratch raw state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=hp.1
  have hr:=WordHashCommonBackendCPUReadyCaptured.correct_cost dataWidth base limit (produced dataWidth base limit frame scratch raw state valid).2 (produced dataWidth base limit frame scratch raw state valid).1
    (WordHashCommonBackendCPUProducerStart.valid_after dataWidth base limit frame scratch raw state valid)
    middle (WordHashCommonBackendOwnedFrontend.prefixInput limit frame scratch raw physical) (WordHashCommonBackendOwnedFrontend.prefixReference base limit frame scratch raw physical).1 b c k o hword
  have option : (produced dataWidth base limit frame scratch raw state valid).2=(WordHashCommonBackendOwnedFrontend.prefixReference base limit frame scratch raw physical).2 := hp.2.1
  have same : WordHashCommonBackendOwnedReadyCaptured.reference base limit (produced dataWidth base limit frame scratch raw state valid).2
      (WordHashCommonBackendOwnedFrontend.prefixInput limit frame scratch raw physical) (WordHashCommonBackendOwnedFrontend.prefixReference base limit frame scratch raw physical).1=
      WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical := by rw [option];rfl
  rw [same] at hr
  exact ⟨hr.1,hr.2.1,Nat.add_le_add hp.2.2 hr.2.2⟩

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) : Valid dataWidth (run dataWidth base limit frame scratch raw state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ (WordHashCommonBackendOwnedFrontend.outputInput base limit frame scratch raw physical) (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).1
    (correct_cost dataWidth base limit frame scratch raw state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned hword).1

theorem stored_actual (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base limit frame scratch raw state valid).1.val.core.memory
      (WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).core ∧
      (run dataWidth base limit frame scratch raw state valid).2=(WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).next := by
  have correct:=correct_cost dataWidth base limit frame scratch raw state valid view input physical bank control cache owned hword
  obtain ⟨following,b,c,_,_⟩:=correct.1
  have same:=WordHashCommonBackendOwnedFrontend.reference_actual dataWidth base limit frame scratch raw physical hword
  have sameCore : (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).1.core=
      (WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).core := congrArg Prod.fst same
  have sameOutput : (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).2=
      (WordHashPhysicalLifecycle.front base.val limit frame scratch raw physical.core).next := congrArg Prod.snd same
  have actual:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  rw [sameCore] at actual
  exact ⟨actual,correct.2.1.trans sameOutput⟩

end DynamicLexBFS.WordHashCommonBackendCPUFrontend
