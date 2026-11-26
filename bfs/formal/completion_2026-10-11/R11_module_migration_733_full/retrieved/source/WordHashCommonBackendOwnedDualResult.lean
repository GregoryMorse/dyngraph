module
public import WordHashCommonBackendOwnedInput

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedDualResult
open WordHashCallerIngress (Input)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)

def tag (dataWidth : Nat) (accepted : Bool) (before : Nat) (result : State dataWidth×Nat) : (State dataWidth×Bool)×Nat :=
  ((result.1,accepted),before+result.2+1)

theorem tag_correct_cost (dataWidth : Nat) (accepted : Bool) (before prior : Nat) (result : State dataWidth×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (budget : Nat)
    (bounded : before≤prior)
    (correct : Rep result.1.current.control physical ∧ Cache dataWidth result.1.current.control.bank.bank.backend ∧
      OwnedRep result.1 input ∧ result.2≤budget) :
    Rep (tag dataWidth accepted before result).1.1.current.control physical ∧
    Cache dataWidth (tag dataWidth accepted before result).1.1.current.control.bank.bank.backend ∧
    OwnedRep (tag dataWidth accepted before result).1.1 input ∧
    (tag dataWidth accepted before result).1.2=accepted ∧
    (tag dataWidth accepted before result).2≤prior+budget+1 :=
  ⟨correct.1,correct.2.1,correct.2.2.1,rfl,
    Nat.add_le_add (Nat.add_le_add bounded correct.2.2.2) (Nat.le_refl 1)⟩

def addResult (dataWidth : Nat) (before : Nat) (result : (State dataWidth×Bool)×Nat) : (State dataWidth×Bool)×Nat :=
  (result.1,before+result.2)

theorem add_result_correct (dataWidth : Nat) (before prior : Nat) (result : (State dataWidth×Bool)×Nat)
    (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth) (accepted : Bool) (budget : Nat)
    (bounded : before≤prior)
    (correct : Rep result.1.1.current.control physical ∧ Cache dataWidth result.1.1.current.control.bank.bank.backend ∧
      OwnedRep result.1.1 input ∧ result.1.2=accepted ∧ result.2≤budget) :
    Rep (addResult dataWidth before result).1.1.current.control physical ∧
    Cache dataWidth (addResult dataWidth before result).1.1.current.control.bank.bank.backend ∧
    OwnedRep (addResult dataWidth before result).1.1 input ∧
    (addResult dataWidth before result).1.2=accepted ∧ (addResult dataWidth before result).2≤prior+budget :=
  ⟨correct.1,correct.2.1,correct.2.2.1,correct.2.2.2.1,Nat.add_le_add bounded correct.2.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendOwnedDualResult
