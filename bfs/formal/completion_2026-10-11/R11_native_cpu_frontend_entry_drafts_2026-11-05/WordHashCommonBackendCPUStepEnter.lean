module
public import WordHashCommonBackendCPUOwnedIngress

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUStepEnter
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
open WordHashCommonBackendOwnedStepEnter (args)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedArguments.run WordHashCommonBackendCPUOwnedIngress.run

def prepared (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedArguments.run dataWidth (args limit frame scratch raw) state valid

def run (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Live dataWidth :=
  WordHashCommonBackendCPUOwnedIngress.run dataWidth WordHashCallerIngress.program (prepared dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUOwnedArguments.incoming dataWidth (args limit frame scratch raw) state valid)

def charge (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Nat :=
  WordHashCommonBackendCPUOwnedArguments.charge dataWidth (args limit frame scratch raw) state+
    WordHashCommonBackendCPUOwnedIngress.charge dataWidth WordHashCallerIngress.program (prepared dataWidth limit frame scratch raw state valid)

theorem correct_cost (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) (view : State dataWidth) (saved : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (bank : Rep dataWidth state.val.core.memory view)
    (control : WordHashCommonBackendControlState.Rep view.current.control physical) (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view saved) :
    Result dataWidth (run dataWidth limit frame scratch raw state valid) saved (WordHashCommonBackendOwnedStepEnter.reference limit frame scratch raw physical) ∧
      charge dataWidth limit frame scratch raw state valid≤3525 := by
  have preparation:=WordHashCommonBackendCPUOwnedArguments.correct_cost dataWidth (args limit frame scratch raw) state valid view saved physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=preparation.1
  have entered:=WordHashCommonBackendCPUOwnedIngress.correct_cost dataWidth WordHashCallerIngress.program
    (prepared dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUOwnedArguments.incoming dataWidth (args limit frame scratch raw) state valid)
    middle saved (WordHashCommonBackendOwnedArguments.input (args limit frame scratch raw) physical.core.store.heap) physical b c k o preparation.2.1
  have last:=entered.2
  rw [WordHashCallerIngress.program_length] at last
  have scalar (a b : Nat) (ha : a≤1392) (hb : b≤27*79) : a+b≤3525 := by as_aux_lemma => omega
  exact ⟨entered.1,scalar _ _ preparation.2.2 last⟩

theorem valid_after (dataWidth : Nat) (limit : Word dataWidth) (frame : Frame dataWidth) (scratch : Packet dataWidth) (raw : Word dataWidth)
    (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth limit frame scratch raw state valid) :=
  WordHashCommonBackendCPUOwnedIngress.valid_after dataWidth WordHashCallerIngress.program (prepared dataWidth limit frame scratch raw state valid)
    (WordHashCommonBackendCPUOwnedArguments.incoming dataWidth (args limit frame scratch raw) state valid)
    (WordHashCommonBackendCPUOwnedArguments.valid_after dataWidth (args limit frame scratch raw) state valid)

end DynamicLexBFS.WordHashCommonBackendCPUStepEnter
