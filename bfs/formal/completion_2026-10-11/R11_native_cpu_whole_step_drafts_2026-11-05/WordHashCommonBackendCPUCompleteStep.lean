module
public import WordHashCommonBackendCPUFrontend
public import WordHashCommonBackendCPUDispatch
public import WordHashCommonBackendOwnedNativeStep

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUCompleteStep
open WordHashLookupPacket (Word Packet)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedCoreSpec (Spec)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUFrontend.run WordHashCommonBackendCPUDispatch.run

def front (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUFrontend.run dataWidth base limit frame scratch raw state valid

def run (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUDispatch.run dataWidth base limit scratch edit (front dataWidth base limit frame scratch raw state valid).2
    (front dataWidth base limit frame scratch raw state valid).1 (WordHashCommonBackendCPUFrontend.valid_after dataWidth base limit frame scratch raw state valid hword) hword

def charge (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :=
  WordHashCommonBackendCPUFrontend.charge dataWidth base limit frame scratch raw state valid+
    WordHashCommonBackendCPUDispatch.charge dataWidth base limit scratch edit (front dataWidth base limit frame scratch raw state valid).2
      (front dataWidth base limit frame scratch raw state valid).1 (WordHashCommonBackendCPUFrontend.valid_after dataWidth base limit frame scratch raw state valid hword) hword

def bound (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (physical : WordHashPhysicalControl.State dataWidth) :=
  let expected:=WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical
  WordHashCommonBackendCPUFrontend.bound+WordHashCommonBackendCPUDispatch.bound dataWidth base limit scratch edit expected.2 expected.1

theorem correct_cost (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Spec dataWidth (run dataWidth base limit frame scratch edit raw state valid hword)
      (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical)
      (WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical) ∧
      charge dataWidth base limit frame scratch edit raw state valid hword≤bound dataWidth base limit frame scratch edit raw physical := by
  have prepared:=WordHashCommonBackendCPUFrontend.correct_cost dataWidth base limit frame scratch raw state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=prepared.1
  have dispatched:=WordHashCommonBackendCPUDispatch.correct_cost dataWidth base limit scratch edit (front dataWidth base limit frame scratch raw state valid).2
    (front dataWidth base limit frame scratch raw state valid).1 (WordHashCommonBackendCPUFrontend.valid_after dataWidth base limit frame scratch raw state valid hword) hword
    middle (WordHashCommonBackendOwnedFrontend.outputInput base limit frame scratch raw physical)
    (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).1 b c k o
  have option : (front dataWidth base limit frame scratch raw state valid).2=(WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).2 := prepared.2.1
  have same : WordHashCommonBackendOwnedDispatch.reference base limit scratch edit (front dataWidth base limit frame scratch raw state valid).2
      (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).1=
      WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical := by rw [option];rfl
  have sameInput : WordHashCommonBackendOwnedDispatch.outputInput base limit scratch edit (front dataWidth base limit frame scratch raw state valid).2
      (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).1=
      WordHashCommonBackendOwnedNativeStep.outputInput base limit frame scratch edit raw physical := by rw [option];rfl
  rw [same,sameInput] at dispatched
  have sameBound : WordHashCommonBackendCPUFrontend.bound+WordHashCommonBackendCPUDispatch.bound dataWidth base limit scratch edit
      (front dataWidth base limit frame scratch raw state valid).2 (WordHashCommonBackendOwnedFrontend.reference base limit frame scratch raw physical).1=
      bound dataWidth base limit frame scratch edit raw physical := by rw [option];rfl
  rw [←sameBound]
  exact ⟨dispatched.1,Nat.add_le_add prepared.2.2 dispatched.2⟩

theorem valid_after (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth) :
    Valid dataWidth (run dataWidth base limit frame scratch edit raw state valid hword).1 :=
  WordHashCommonBackendCPUDispatch.valid_after dataWidth base limit scratch edit (front dataWidth base limit frame scratch raw state valid).2
    (front dataWidth base limit frame scratch raw state valid).1 (WordHashCommonBackendCPUFrontend.valid_after dataWidth base limit frame scratch raw state valid hword) hword

theorem stored_actual (dataWidth : Nat) (base limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth)
    (edit : WordHashResizeMode.Edit dataWidth) (raw : Word dataWidth) (state : Live dataWidth) (valid : Valid dataWidth state) (hword : 7<2^dataWidth)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base limit frame scratch edit raw state valid hword).1.val.core.memory
      (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).core ∧
      (run dataWidth base limit frame scratch edit raw state valid hword).2=
        (WordHashCommonBackendOwnedNativeStep.reference base limit frame scratch edit raw physical).accepted := by
  have result:=correct_cost dataWidth base limit frame scratch edit raw state valid hword view input physical bank control cache owned
  exact ⟨WordHashCommonBackendCPUOwnedCoreSpec.stored_core dataWidth _ _ _ result.1,result.1.accepted⟩

end DynamicLexBFS.WordHashCommonBackendCPUCompleteStep
