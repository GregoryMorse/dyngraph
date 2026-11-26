module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCoreResult
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCore (CoreRep)
open WordHashCallerIngress (Input)

structure Spec (dataWidth : Nat) (actual : (State dataWidth×Bool)×Nat)
    (expected : WordHashPhysicalCore.Outcome dataWidth) (input : Input dataWidth) (budget : Nat) : Prop where
  represented : CoreRep dataWidth actual.1.1.current.control.bank.bank.backend expected.core
  cached : Cache dataWidth actual.1.1.current.control.bank.bank.backend
  owned : OwnedRep actual.1.1 input
  frame : input.frame=expected.frame
  heap : input.heap=expected.core.store.heap
  accepted : actual.1.2=expected.accepted
  charged : actual.2≤budget

def addCharge {S : Type} (prior : Nat) (actual : (S×Bool)×Nat) : (S×Bool)×Nat :=
  (actual.1,prior+actual.2)

theorem add_charge_fields {S : Type} (prior : Nat) (actual : (S×Bool)×Nat) :
    (addCharge prior actual).1=actual.1 ∧ (addCharge prior actual).2=prior+actual.2 := ⟨rfl,rfl⟩

theorem of_coupled (dataWidth : Nat) (actual : (State dataWidth×Bool)×Nat)
    (expected : WordHashPhysicalCore.Outcome dataWidth) (input : Input dataWidth) (budget : Nat)
    (h : CoreRep dataWidth actual.1.1.current.control.bank.bank.backend expected.core ∧
      Cache dataWidth actual.1.1.current.control.bank.bank.backend ∧ OwnedRep actual.1.1 input ∧
      input.frame=expected.frame ∧ actual.1.2=expected.accepted ∧ actual.2≤budget)
    (heap : input.heap=expected.core.store.heap) : Spec dataWidth actual expected input budget :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,heap,h.2.2.2.2.1,h.2.2.2.2.2⟩

theorem to_coupled (dataWidth : Nat) (actual : (State dataWidth×Bool)×Nat)
    (expected : WordHashPhysicalCore.Outcome dataWidth) (input : Input dataWidth) (budget : Nat)
    (h : Spec dataWidth actual expected input budget) :
    CoreRep dataWidth actual.1.1.current.control.bank.bank.backend expected.core ∧
      Cache dataWidth actual.1.1.current.control.bank.bank.backend ∧ OwnedRep actual.1.1 input ∧
      input.frame=expected.frame ∧ actual.1.2=expected.accepted ∧ actual.2≤budget :=
  ⟨h.represented,h.cached,h.owned,h.frame,h.accepted,h.charged⟩

theorem add_charge_correct (dataWidth : Nat) (prior allowance : Nat) (actual : (State dataWidth×Bool)×Nat)
    (expected : WordHashPhysicalCore.Outcome dataWidth) (input : Input dataWidth) (budget : Nat)
    (bounded : prior≤allowance) (h : Spec dataWidth actual expected input budget) :
    Spec dataWidth (addCharge prior actual) expected input (allowance+budget) := by
  have fields:=add_charge_fields prior actual
  refine ⟨?_,?_,?_,h.frame,h.heap,?_,?_⟩
  · rw [fields.1];exact h.represented
  · rw [fields.1];exact h.cached
  · rw [fields.1];exact h.owned
  · rw [fields.1];exact h.accepted
  · rw [fields.2];exact Nat.add_le_add bounded h.charged

end DynamicLexBFS.WordHashCommonBackendOwnedCoreResult
