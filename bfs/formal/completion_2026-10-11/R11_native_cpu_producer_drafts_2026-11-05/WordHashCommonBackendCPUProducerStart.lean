module
public import WordHashCommonBackendCPUProducer
public import WordHashCommonBackendOwnedProducerStart

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProducerStart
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUProducerPrefix.run WordHashCommonBackendCPUProducer.run

def prefixed (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUProducerPrefix.run dataWidth limit frame scratch raw state valid

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUProducer.run dataWidth base raw (prefixed dataWidth limit frame scratch raw state valid)
      (WordHashCommonBackendCPUProducerPrefix.valid_after dataWidth limit frame scratch raw state valid)

def charge (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUProducerPrefix.charge dataWidth limit frame scratch raw state valid+
    WordHashCommonBackendCPUProducer.charge dataWidth base raw (prefixed dataWidth limit frame scratch raw state valid)
      (WordHashCommonBackendCPUProducerPrefix.valid_after dataWidth limit frame scratch raw state valid)

def bound : Nat := WordHashCommonROMNativeCall.allowance+5204+WordHashCommonBackendCPUProducer.bound

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth base limit frame scratch raw state valid).1 (WordHashCommonBackendOwnedProducerStart.outputInput limit frame scratch raw physical)
      (WordHashCommonBackendOwnedProducerStart.reference base limit frame scratch raw physical).1 ∧
      (run dataWidth base limit frame scratch raw state valid).2=(WordHashCommonBackendOwnedProducerStart.reference base limit frame scratch raw physical).2 ∧
      charge dataWidth base limit frame scratch raw state valid≤bound := by
  have prefixResult:=WordHashCommonBackendCPUProducerPrefix.correct_cost dataWidth limit frame scratch raw state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=prefixResult.1
  have produced:=WordHashCommonBackendCPUProducer.correct_cost dataWidth base raw (prefixed dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUProducerPrefix.valid_after dataWidth limit frame scratch raw state valid) middle
    (WordHashCommonBackendOwnedProducerStart.outputInput limit frame scratch raw physical)
    (WordHashCommonBackendOwnedProducerStart.prefixReference limit frame scratch raw physical) b c k o hword
  exact ⟨produced.1,produced.2.1,Nat.add_le_add prefixResult.2 produced.2.2⟩

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth base limit frame scratch raw state valid).1 :=
  WordHashCommonBackendCPUProducer.valid_after dataWidth base raw (prefixed dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUProducerPrefix.valid_after dataWidth limit frame scratch raw state valid)

theorem stored_actual (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base limit frame scratch raw state valid).1.val.core.memory
      (WordHashPhysicalProducer.start base.val limit frame scratch raw physical.core).1 ∧
      (run dataWidth base limit frame scratch raw state valid).2=(WordHashPhysicalProducer.start base.val limit frame scratch raw physical.core).2 := by
  have correct:=correct_cost dataWidth base limit frame scratch raw state valid view input physical bank control cache owned hword
  obtain ⟨following,b,c,_,_⟩:=correct.1
  have same:=WordHashCommonBackendOwnedProducerStart.reference_actual dataWidth base limit frame scratch raw physical
  have actual:=WordHashCommonBackendCPUStoredCore.transport dataWidth _ following b _ c.1
  have sameCore : (WordHashCommonBackendOwnedProducerStart.reference base limit frame scratch raw physical).1.core=
      (WordHashPhysicalProducer.start base.val limit frame scratch raw physical.core).1 := congrArg Prod.fst same
  have sameOutput : (WordHashCommonBackendOwnedProducerStart.reference base limit frame scratch raw physical).2=
      (WordHashPhysicalProducer.start base.val limit frame scratch raw physical.core).2 := congrArg Prod.snd same
  rw [sameCore] at actual
  exact ⟨actual,correct.2.1.trans sameOutput⟩

end DynamicLexBFS.WordHashCommonBackendCPUProducerStart
