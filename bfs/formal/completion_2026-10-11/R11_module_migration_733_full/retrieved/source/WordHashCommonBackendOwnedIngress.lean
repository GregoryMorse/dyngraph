module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedIngress
open WordHashCallerIngress (Input Instruction)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def run (dataWidth : Nat) (code : List Instruction) (state : State dataWidth) : State dataWidth×Nat :=
  let entered:=WordHashCommonBackendIngress.profile dataWidth code state.current.control.bank.bank
  WordHashCommonBackendOwnedCaller.withIngress dataWidth state entered

def reference {dataWidth : Nat} (code : List Instruction) (args : Input dataWidth)
    (physical : WordHashPhysicalControl.State dataWidth) : WordHashPhysicalControl.State dataWidth :=
  {physical with core:=WordHashPhysicalCaller.ingress args code physical.core}

theorem run_correct_cost (dataWidth : Nat) (code : List Instruction) (state : State dataWidth)
    (oldInput args : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (h : Rep state.current.control physical) (cache : Cache dataWidth state.current.control.bank.bank.backend)
    (owned : OwnedRep state oldInput)
    (incoming : WordHashCommonBackendIngress.InputRep state.current.control.bank.bank args) :
    Rep (run dataWidth code state).1.current.control (reference code args physical) ∧
    Cache dataWidth (run dataWidth code state).1.current.control.bank.bank.backend ∧
    OwnedRep (run dataWidth code state).1 oldInput ∧
    WordHashCommonBackendIngress.InputRep (run dataWidth code state).1.current.control.bank.bank args ∧
    (run dataWidth code state).2≤6*code.length := by
  have result:=WordHashCommonBackendIngress.run_correct_cost dataWidth code state.current.control.bank.bank
    args physical.core h.1 cache incoming
  rw [WordHashCommonBackendIngress.run_eq_profile] at result
  exact ⟨⟨result.1,h.2⟩,result.2.1,owned,result.2.2.1,result.2.2.2⟩

theorem run_ready (dataWidth : Nat) (code : List Instruction) (state : State dataWidth)
    (args : Input dataWidth) (ready : WordHashCommonBackendOwnedInput.Ready dataWidth state)
    (incoming : WordHashCommonBackendIngress.InputRep state.current.control.bank.bank args) :
    WordHashCommonBackendOwnedInput.Ready dataWidth (run dataWidth code state).1 := by
  obtain ⟨cache,oldInput,physical,h,owned⟩:=ready
  have result:=run_correct_cost dataWidth code state oldInput args physical h cache owned incoming
  exact ⟨result.2.1,oldInput,reference code args physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedIngress
