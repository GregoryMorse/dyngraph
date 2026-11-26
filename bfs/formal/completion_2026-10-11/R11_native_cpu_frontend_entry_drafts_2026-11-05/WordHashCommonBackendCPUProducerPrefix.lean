module
public import WordHashCommonBackendCPURawCaptured
public import WordHashCommonBackendOwnedProducerPrefix

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUProducerPrefix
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUStepEnter.run WordHashCommonBackendCPURawCaptured.run

def entered (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth := WordHashCommonBackendCPUStepEnter.run dataWidth limit frame scratch raw state valid

def run (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPURawCaptured.run dataWidth .save (entered dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch raw state valid)

def charge (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUStepEnter.charge dataWidth limit frame scratch raw state valid+
    WordHashCommonBackendCPURawCaptured.charge dataWidth .save (entered dataWidth limit frame scratch raw state valid)
      (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch raw state valid)

theorem correct_cost (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (saved : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth limit frame scratch raw state valid) (WordHashCommonBackendOwnedProducerPrefix.outputInput limit frame scratch raw physical)
      (WordHashCommonBackendOwnedProducerPrefix.reference limit frame scratch raw physical) ∧
      charge dataWidth limit frame scratch raw state valid≤WordHashCommonROMNativeCall.allowance+5204 := by
  have entry:=WordHashCommonBackendCPUStepEnter.correct_cost dataWidth limit frame scratch raw state valid view saved physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=entry.1
  have called:=WordHashCommonBackendCPURawCaptured.correct_cost dataWidth .save (entered dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch raw state valid) middle saved
    (WordHashCommonBackendOwnedStepEnter.reference limit frame scratch raw physical) b c k o
  have scalar (a b allowance : Nat) (ha : a≤3525) (hb : b≤allowance+1679) : a+b≤allowance+5204 := by as_aux_lemma => omega
  exact ⟨called.1,scalar _ _ _ entry.2 called.2⟩

theorem valid_after (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth limit frame scratch raw state valid) :=
  WordHashCommonBackendCPURawCaptured.valid_after dataWidth .save (entered dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUStepEnter.valid_after dataWidth limit frame scratch raw state valid)

end DynamicLexBFS.WordHashCommonBackendCPUProducerPrefix
