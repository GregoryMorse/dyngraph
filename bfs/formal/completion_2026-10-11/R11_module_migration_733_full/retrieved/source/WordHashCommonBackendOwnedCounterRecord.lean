module
public import WordHashCommonBackendOwnedOtherCounters

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCounterRecord
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def run (dataWidth : Nat) (destination : Bool) (state : State dataWidth) : State dataWidth×Nat :=
  let recorded:=WordHashCommonBackendCounterResult.profile dataWidth destination state.current.control
  let current:=WordHashCommonBackendControlLimit.replaceControl dataWidth state.current recorded
  ({state with current:=current.1},current.2)

theorem run_correct_cost (dataWidth : Nat) (destination : Bool) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth destination state).1.current.control (WordHashCommonBackendCounterResult.reference destination physical) ∧
    Cache dataWidth (run dataWidth destination state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth destination state).1 input ∧ (run dataWidth destination state).2≤12 := by
  have hp:=WordHashCommonBackendCounterResult.profile_refines dataWidth destination state.current.control physical h cache
  exact ⟨hp.1,hp.2.1,owned,hp.2.2⟩

theorem run_ready (dataWidth : Nat) (destination : Bool) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth destination state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth destination state input physical h cache owned
  exact ⟨hp.2.1,input,WordHashCommonBackendCounterResult.reference destination physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCounterRecord
