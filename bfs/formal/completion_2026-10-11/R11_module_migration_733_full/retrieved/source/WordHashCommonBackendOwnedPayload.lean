module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPayload
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Operand meaning Ready withBackend)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonROMLayout (layout budget)

def run (dataWidth : Nat) (operand : Operand) (state : State dataWidth) : State dataWidth×Nat :=
  let loaded:=WordHashCommonBackendOwnedInput.load dataWidth operand state
  let copied:=WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.copy dataWidth .value .address)
    loaded.1.current.control.bank.bank.backend
  (withBackend dataWidth loaded.1 copied.1,loaded.2+copied.2)

theorem run_correct_cost (dataWidth : Nat) (operand : Operand) (state : State dataWidth)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) :
    Rep (run dataWidth operand state).1.current.control physical ∧
    Cache dataWidth (run dataWidth operand state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth operand state).1 input ∧
    (run dataWidth operand state).1.current.control.bank.bank.incoming=state.current.control.bank.bank.incoming ∧
    (run dataWidth operand state).1.current.control.bank.bank.backend.extra .address=
      WordHashCommonRAM.data (layout dataWidth budget) (meaning operand input physical) ∧
    (run dataWidth operand state).2≤7 := by
  let loaded:=WordHashCommonBackendOwnedInput.load dataWidth operand state
  let copied:=WordHashCommonBackendMachine.execute (WordHashCommonBackendActions.copy dataWidth .value .address)
    loaded.1.current.control.bank.bank.backend
  have hl:=WordHashCommonBackendOwnedInput.load_refines dataWidth operand state input physical h cache owned
  have hs:=WordHashCommonBackendOwnedInput.load_preserves dataWidth operand state
  obtain ⟨address,word,hr⟩:=hl.1.1
  have hc:=WordHashCommonBackendAtomic.copy_refines dataWidth .value .address loaded.1.current.control.bank.bank.backend
    ⟨physical.core,address,word⟩ hr hl.2.1
  refine ⟨WordHashCommonBackendOwnedInput.with_backend_rep dataWidth loaded.1 copied.1 physical hl.1
    (WordHashCommonBackendCore.full_core dataWidth _ _ hc.1),hc.2,?_,hs.2,?_,?_⟩
  · intro source
    exact (congrArg (fun words=>words source) hs.1).trans (owned source)
  · change copied.1.extra .address=_
    change loaded.1.current.control.bank.bank.backend.extra .value=_
    exact hl.2.2.1
  · change loaded.2+copied.2≤7
    have count:=WordHashCommonBackendActions.copy_count dataWidth .value .address loaded.1.current.control.bank.bank.backend
    change copied.2=2 at count
    rw [count]
    have bounded:=hl.2.2.2
    change loaded.2≤5 at bounded
    omega

theorem run_ready (dataWidth : Nat) (operand : Operand) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth operand state).1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth operand state input physical h cache owned
  exact ⟨hp.2.1,input,physical,hp.1,hp.2.2.1⟩

theorem bank_ready (dataWidth : Nat) (operand : Operand) (state : State dataWidth)
    (ready : Ready dataWidth state)
    (bankReady : WordHashCommonBackendBankState.Ready dataWidth state.current.control.bank.bank) :
    WordHashCommonBackendBankState.Ready dataWidth (run dataWidth operand state).1.current.control.bank.bank := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  obtain ⟨_,_,callInput,_,hi⟩:=bankReady
  have hp:=run_correct_cost dataWidth operand state input physical h cache owned
  refine ⟨hp.2.1,physical.core,callInput,hp.1.1,?_⟩
  intro source
  exact (congrArg (fun incoming=>incoming source) hp.2.2.2.1).trans (hi source)

end DynamicLexBFS.WordHashCommonBackendOwnedPayload
