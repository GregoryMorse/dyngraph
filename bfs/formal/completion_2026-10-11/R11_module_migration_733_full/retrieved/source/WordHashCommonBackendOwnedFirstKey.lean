module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFirstKey
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Source Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonROMLayout (layout budget)

def updated {dataWidth : Nat} (input : Input dataWidth) (key : Word dataWidth) : Input dataWidth :=
  {input with fuel:=key}

theorem updated_read (dataWidth : Nat) (input : Input dataWidth) (key : Word dataWidth) (source : Source) :
    WordHashCallerIngress.read (updated input key) source=
      if source=Source.argument .start then key else WordHashCallerIngress.read input source := by
  cases source with
  | frame field => rfl
  | packet field => rfl
  | argument field => cases field <;> rfl

-- Reuse an owned argument word; original frame, packet and limit stay stored.
def capture (dataWidth : Nat) (state : State dataWidth) : State dataWidth×Nat :=
  ({state with owned:=fun source=>if source=Source.argument .start then
    state.current.control.bank.bank.backend.extra .value else state.owned source},1)

def run (dataWidth : Nat) (operand : Operand) (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendOwnedInput.load dataWidth operand state
  let copied:=capture dataWidth loaded.1
  (copied.1,loaded.2+copied.2)

theorem run_correct_cost (dataWidth : Nat) (operand : Operand) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth operand state).1.current.control physical ∧
    Cache dataWidth (run dataWidth operand state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth operand state).1 (updated input (meaning operand input physical)) ∧
    (run dataWidth operand state).2≤6 := by
  have hl:=WordHashCommonBackendOwnedInput.load_refines dataWidth operand state input physical h cache owned
  have hp:=WordHashCommonBackendOwnedInput.load_preserves dataWidth operand state
  refine ⟨hl.1,hl.2.1,?_,?_⟩
  · intro source
    change (if source=Source.argument .start then
      (WordHashCommonBackendOwnedInput.load dataWidth operand state).1.current.control.bank.bank.backend.extra .value
      else (WordHashCommonBackendOwnedInput.load dataWidth operand state).1.owned source)=_
    by_cases same : source=Source.argument .start
    · have changed:=(updated_read dataWidth input (meaning operand input physical) source).trans (ite_eq_left same)
      have encoded:=congrArg (fun word : Word dataWidth=>WordHashCommonRAM.data (layout dataWidth budget) word) changed
      exact (ite_eq_left same).trans (hl.2.2.1.trans encoded.symm)
    · have changed:=(updated_read dataWidth input (meaning operand input physical) source).trans (ite_eq_right same)
      have encoded:=congrArg (fun word : Word dataWidth=>WordHashCommonRAM.data (layout dataWidth budget) word) changed
      exact (ite_eq_right same).trans
        (((congrArg (fun words=>words source) hp.1).trans (owned source)).trans encoded.symm)
  · change (WordHashCommonBackendOwnedInput.load dataWidth operand state).2+1≤6
    have hc:=hl.2.2.2
    omega

theorem run_ready (dataWidth : Nat) (operand : Operand) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth operand state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth operand state input physical h cache owned
  exact ⟨hp.2.1,updated input (meaning operand input physical),physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedFirstKey
