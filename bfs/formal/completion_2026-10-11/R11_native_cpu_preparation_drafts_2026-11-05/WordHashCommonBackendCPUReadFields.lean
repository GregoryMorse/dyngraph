module
public import WordHashCommonBackendCPUProducerStart

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUReadFields
open WordHashLookupPacket (Word)
open WordHashInteriorUnlinkCost (Source)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUWordRead.run

def output {A R : Type} (dataWidth : Nat) (source : A→Source) (put : R→A→Word dataWidth→R)
    (physical : WordHashPhysicalControl.State dataWidth) : List A→R→R
  | [],initial => initial
  | field::rest,initial => output dataWidth source put physical rest (put initial field (WordHashCommonBackendPairGuard.meaning (source field) physical.core))

def run {A R : Type} (dataWidth : Nat) (source : A→Source) (put : R→A→Word dataWidth→R) :
    List A→R→(state : Live dataWidth)→Valid dataWidth state→Live dataWidth × R
  | [],initial,state,_ => (state,initial)
  | field::rest,initial,state,valid =>
    let read:=WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid
    run dataWidth source put rest (put initial field read.2) read.1 (WordHashCommonBackendCPUWordRead.valid_after dataWidth (source field) state valid)

def charge {A R : Type} (dataWidth : Nat) (source : A→Source) (put : R→A→Word dataWidth→R) :
    List A→R→(state : Live dataWidth)→Valid dataWidth state→Nat
  | [],_,_,_ => 0
  | field::rest,initial,state,valid =>
    let read:=WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid
    WordHashCommonBackendCPUWordRead.charge dataWidth (source field) state+
      charge dataWidth source put rest (put initial field read.2) read.1 (WordHashCommonBackendCPUWordRead.valid_after dataWidth (source field) state valid)

theorem correct_cost {A R : Type} (dataWidth : Nat) (source : A→Source) (put : R→A→Word dataWidth→R)
    (fields : List A) (initial : R) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth source put fields initial state valid).1 input physical ∧
      (run dataWidth source put fields initial state valid).2=output dataWidth source put physical fields initial ∧
      charge dataWidth source put fields initial state valid≤40*fields.length := by
  induction fields generalizing state view initial with
  | nil => exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.le_refl 0⟩
  | cons field rest ih =>
    have read:=WordHashCommonBackendCPUWordRead.correct_cost dataWidth (source field) state valid view input physical bank control cache owned
    obtain ⟨middle,b,c,k,o⟩:=read.1
    have tail:=ih (put initial field (WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).2)
      (WordHashCommonBackendCPUWordRead.run dataWidth (source field) state valid).1
      (WordHashCommonBackendCPUWordRead.valid_after dataWidth (source field) state valid) middle b c k o
    refine ⟨tail.1,?_,?_⟩
    · simpa only [run,output,read.2.1] using tail.2.1
    · have scalar (a b n : Nat) (ha : a≤40) (hb : b≤40*n) : a+b≤40*(n+1) := by as_aux_lemma => omega
      exact scalar _ _ _ read.2.2 tail.2.2

theorem valid_after {A R : Type} (dataWidth : Nat) (source : A→Source) (put : R→A→Word dataWidth→R)
    (fields : List A) (initial : R) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth source put fields initial state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input physical
    (correct_cost dataWidth source put fields initial state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUReadFields
