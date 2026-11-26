module
public import WordHashCommonBackendOwnedCurrentFrameResult
public import WordHashCommonBackendOwnedReservation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedFrameReturn
open WordHashLookupPacket (Word)
open WordHashFlatControl (Frame)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def readSome (width : Nat) (state : State width) : (State width×Option (Frame width))×Nat :=
  let read:=WordHashCommonBackendOwnedFrameRead.run width state
  WordHashCommonBackendOwnedReservation.someResult read

def enterSome (width : Nat) (state : State width) : (State width×Option (Frame width))×Nat :=
  let entered:=WordHashCommonBackendOwnedCurrentFrameResult.run width .entered state
  WordHashCommonBackendOwnedReservation.someResult entered

def enterBound : Nat := WordHashCommonBackendOwnedCurrentFrameResult.bound+1

attribute [local irreducible] WordHashCommonBackendOwnedFrameRead.run WordHashCommonBackendOwnedCurrentFrameResult.run

theorem read_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (readSome width state).1.1.current.control physical ∧
    Cache width (readSome width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (readSome width state).1.1 input ∧
    (readSome width state).1.2=some (WordHashFlatABI.view physical.core.store).frame ∧ (readSome width state).2≤348 := by
  have result:=WordHashCommonBackendOwnedFrameRead.run_correct_cost width state input physical h cache owned
  have fields : (readSome width state).1.1=(WordHashCommonBackendOwnedFrameRead.run width state).1.1 ∧
      (readSome width state).1.2=some (WordHashCommonBackendOwnedFrameRead.run width state).1.2 ∧
      (readSome width state).2=(WordHashCommonBackendOwnedFrameRead.run width state).2+1 :=
    WordHashCommonBackendOwnedReservation.some_fields (WordHashCommonBackendOwnedFrameRead.run width state)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact result.1
  · rw [fields.1];exact result.2.1
  · rw [fields.1];exact result.2.2.1
  · rw [fields.2.1,result.2.2.2.1]
  · rw [fields.2.2];have bounded:=result.2.2.2.2;omega

theorem enter_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (enterSome width state).1.1.current.control (WordHashCommonBackendOwnedCurrentFrameResult.reference .entered physical).1 ∧
    Cache width (enterSome width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (enterSome width state).1.1 input ∧
    (enterSome width state).1.2=some (WordHashCommonBackendOwnedCurrentFrameResult.reference .entered physical).2 ∧
    (enterSome width state).2≤enterBound := by
  have result:=WordHashCommonBackendOwnedCurrentFrameResult.run_correct_cost width .entered state input physical h cache owned
  have fields : (enterSome width state).1.1=(WordHashCommonBackendOwnedCurrentFrameResult.run width .entered state).1.1 ∧
      (enterSome width state).1.2=some (WordHashCommonBackendOwnedCurrentFrameResult.run width .entered state).1.2 ∧
      (enterSome width state).2=(WordHashCommonBackendOwnedCurrentFrameResult.run width .entered state).2+1 :=
    WordHashCommonBackendOwnedReservation.some_fields (WordHashCommonBackendOwnedCurrentFrameResult.run width .entered state)
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact result.1
  · rw [fields.1];exact result.2.1
  · rw [fields.1];exact result.2.2.1
  · rw [fields.2.1,result.2.2.2.1]
  · rw [fields.2.2];exact Nat.add_le_add_right result.2.2.2.2 1

end DynamicLexBFS.WordHashCommonBackendOwnedFrameReturn
