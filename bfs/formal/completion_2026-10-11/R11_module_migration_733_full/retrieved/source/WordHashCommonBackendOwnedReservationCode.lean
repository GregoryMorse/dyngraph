module
public import WordHashCommonBackendOwnedPreparationDecision

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedReservationCode
open WordHashLookupPacket (Word word)
open WordHashCommonBackendOwnedPreparationDecision (Code)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def code : Code :=
  .branch .positive
    (.branch .exceeds .none
      (.branch .firstFree
        (.step .firstRequested (.step .secondExisting (.step .firstLane (.some (.register (.parameter .salt))))))
        (.branch .secondFree
          (.step .firstExisting (.step .secondRequested (.step .secondLane (.some (.register (.parameter .salt))))))
          .none)))
    .none

def reference {width : Nat} (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Word width) :=
  let reserved:=WordHashPhysicalPreparation.reserve physical.core
  ({physical with core:=reserved.1},reserved.2.map (fun context=>context.capacity))

theorem code_reference (width : Nat) (physical : WordHashPhysicalControl.State width) :
    WordHashCommonBackendOwnedPreparationDecision.reference (word width 0) (word width 0) (word width 0) code physical=
      reference physical := by
  simp only [code,WordHashCommonBackendOwnedPreparationDecision.reference,reference,
    WordHashPhysicalPreparation.reserve,WordHashPhysicalPreparation.primitive,
    WordHashCommonBackendPairGuard.meaning,WordHashInteriorUnlinkCost.read,WordHashPhysicalStack.snapshot,
    WordHashPhysicalPreparation.reservationView]
  repeat' first | rfl | (split <;> try simp_all)

theorem code_budget : WordHashCommonBackendOwnedPreparationDecision.budget code=186 := by decide

def run (width : Nat) (state : State width) : (State width×Option (Word width))×Nat :=
  WordHashCommonBackendOwnedPreparationDecision.run width (word width 0) (word width 0) (word width 0) code state

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width state).1.1.current.control (reference physical).1 ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧ (run width state).1.2=(reference physical).2 ∧ (run width state).2≤186 := by
  have result:=WordHashCommonBackendOwnedPreparationDecision.run_correct_cost width
    (word width 0) (word width 0) (word width 0) code state input physical h cache owned hword
  rw [code_reference width physical,code_budget] at result
  exact result

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width state).1.1 :=
  WordHashCommonBackendOwnedPreparationDecision.run_ready width (word width 0) (word width 0) (word width 0) code state ready hword

end DynamicLexBFS.WordHashCommonBackendOwnedReservationCode
