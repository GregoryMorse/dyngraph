module
public import WordHashCommonBackendValueZero
public import WordHashCommonBackendOwnedDualResult

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCounterZero
open WordHashLookupPacket (Word)
open WordHashCallerIngress (Input)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready withBackend)
open WordHashCommonBackendControlState (Counter Rep value)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonBackendValueZero.profile

def checked (dataWidth : Nat) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  let result:=WordHashCommonBackendValueZero.profile dataWidth state.current.control.bank.bank.backend
  ((withBackend dataWidth state result.1.1,result.1.2),result.2)

theorem checked_correct_cost (dataWidth : Nat) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input)
    (loadedValue : Word dataWidth)
    (loaded : state.current.control.bank.bank.backend.extra .value=WordHashCommonRAM.data (layout dataWidth budget) loadedValue) :
    Rep (checked dataWidth state).1.1.current.control physical ∧
    Cache dataWidth (checked dataWidth state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (checked dataWidth state).1.1 input ∧
    (checked dataWidth state).1.2=decide (loadedValue.val=0) ∧ (checked dataWidth state).2≤5 := by
  have hp:=WordHashCommonBackendValueZero.profile_correct_cost dataWidth state.current.control.bank.bank.backend
    physical.core h.1 cache loadedValue loaded
  exact ⟨WordHashCommonBackendOwnedInput.with_backend_rep dataWidth state
    (WordHashCommonBackendValueZero.profile dataWidth state.current.control.bank.bank.backend).1.1 physical h hp.1,
    hp.2.1,owned,hp.2.2.1,hp.2.2.2⟩

def finish (dataWidth : Nat) (loaded : State dataWidth×Nat) : (State dataWidth×Bool)×Nat :=
  WordHashCommonBackendOwnedDualResult.addResult dataWidth loaded.2 (checked dataWidth loaded.1)

theorem finish_correct_cost (dataWidth : Nat) (loaded : State dataWidth×Nat) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep loaded.1.current.control physical)
    (cache : Cache dataWidth loaded.1.current.control.bank.bank.backend) (owned : OwnedRep loaded.1 input)
    (loadedValue : Word dataWidth)
    (hv : loaded.1.current.control.bank.bank.backend.extra .value=WordHashCommonRAM.data (layout dataWidth budget) loadedValue)
    (prior : Nat) (bounded : loaded.2≤prior) :
    Rep (finish dataWidth loaded).1.1.current.control physical ∧
    Cache dataWidth (finish dataWidth loaded).1.1.current.control.bank.bank.backend ∧
    OwnedRep (finish dataWidth loaded).1.1 input ∧
    (finish dataWidth loaded).1.2=decide (loadedValue.val=0) ∧ (finish dataWidth loaded).2≤prior+5 := by
  have hp:=checked_correct_cost dataWidth loaded.1 input physical h cache owned loadedValue hv
  exact WordHashCommonBackendOwnedDualResult.add_result_correct dataWidth loaded.2 prior
    (checked dataWidth loaded.1) input physical (decide (loadedValue.val=0)) 5 bounded hp

def run (dataWidth : Nat) (counter : Counter) (state : State dataWidth) : (State dataWidth×Bool)×Nat :=
  finish dataWidth (WordHashCommonBackendOwnedInput.load dataWidth (.counter counter) state)

theorem run_correct_cost (dataWidth : Nat) (counter : Counter) (state : State dataWidth) (input : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) (h : Rep state.current.control physical)
    (cache : Cache dataWidth state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run dataWidth counter state).1.1.current.control physical ∧
    Cache dataWidth (run dataWidth counter state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth counter state).1.1 input ∧
    (run dataWidth counter state).1.2=decide ((value physical counter).val=0) ∧
    (run dataWidth counter state).2≤6 := by
  have hl:=WordHashCommonBackendOwnedInput.load_refines dataWidth (.counter counter) state input physical h cache owned
  have preserved:=WordHashCommonBackendOwnedInput.load_preserves dataWidth (.counter counter) state
  have ho : OwnedRep (WordHashCommonBackendOwnedInput.load dataWidth (.counter counter) state).1 input := by
    intro source
    exact (congrArg (fun words=>words source) preserved.1).trans (owned source)
  have count : (WordHashCommonBackendOwnedInput.load dataWidth (.counter counter) state).2≤1 := Nat.le_refl 1
  exact finish_correct_cost dataWidth (WordHashCommonBackendOwnedInput.load dataWidth (.counter counter) state)
    input physical hl.1 hl.2.1 ho (value physical counter) hl.2.2.1 1 count

theorem run_ready (dataWidth : Nat) (counter : Counter) (state : State dataWidth) (ready : Ready dataWidth state) :
    Ready dataWidth (run dataWidth counter state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have hp:=run_correct_cost dataWidth counter state input physical h cache owned
  exact ⟨hp.2.1,input,physical,hp.1,hp.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCounterZero
