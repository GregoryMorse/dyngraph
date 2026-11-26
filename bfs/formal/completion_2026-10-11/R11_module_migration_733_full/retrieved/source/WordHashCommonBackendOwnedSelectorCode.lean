module
public import WordHashCommonBackendOwnedDecision
public import WordHashPhysicalProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedSelectorCode
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedDecision (Code)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def body : Code :=
  .branch (.register (.frame .current .tag)) (.literal 1) .equal .none
    (.branch (.register (.frame .current .count)) (.register (.frame .current .oldCapacity)) .equal
      (.step (.bump true (.register (.argument .start)) (.argument .start)) (.some (.register (.argument .start))))
      (.branch (.register (.frame .current .oldCapacity)) (.literal 8) .less .none
        (.step (.shift .right (.register (.frame .current .oldCapacity)) (.literal 2) (.argument .capacity))
          (.branch (.register (.argument .capacity)) (.register (.frame .current .count)) .less .none
            (.step (.bump false (.register (.argument .start)) (.argument .start)) (.some (.register (.argument .start))))))))

def code : Code :=
  .branch (.register (.frame .current .source)) (.literal 1) .equal
    (.step (.copy (.register (.frame .current .secondBits)) (.argument .start)) body)
    (.step (.copy (.register (.frame .current .firstBits)) (.argument .start)) body)

def reference {width : Nat} (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Word width) :=
  let selected:=WordHashPhysicalProducer.choose physical.core
  ({physical with core:=selected.1},selected.2)

theorem code_reference (width : Nat) (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    WordHashCommonBackendOwnedDecision.reference code physical=reference physical := by
  have one:=WordHashLookupPacket.word_value width 1 (by omega : 1<2^width)
  have two:=WordHashLookupPacket.word_value width 2 (by omega : 2<2^width)
  simp only [code,body,WordHashCommonBackendOwnedDecision.reference,reference,WordHashPhysicalProducer.choose,
    WordHashCommonBackendOwnedArithmetic.reference,WordHashCommonBackendRegisterArithmetic.reference,
    WordHashCommonBackendRegisterArithmetic.destination,WordHashCommonBackendRegisterArithmetic.value,
    WordHashCommonBackendGuard.reference,WordHashCommonBackendPairGuard.meaning,WordHashPhysicalStack.snapshot,
    WordHashInteriorUnlinkCost.read,WordHashCommonBackendShiftRegister.value,
    WordHashPhysicalProducer.selectorExecute,WordHashInteriorSelector.execute,WordHashInteriorSelector.test,
    one,two,decide_eq_true_eq,ite_true]
  repeat' first | rfl | (split <;> try simp_all)

theorem code_budget : WordHashCommonBackendOwnedDecision.budget code=162 := by decide

def run (width : Nat) (state : State width) : (State width×Option (Word width))×Nat :=
  WordHashCommonBackendOwnedDecision.run width code state

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width state).1.1.current.control (reference physical).1 ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧ (run width state).1.2=(reference physical).2 ∧ (run width state).2≤162 := by
  have result:=WordHashCommonBackendOwnedDecision.run_correct_cost width code state input physical h cache owned
  rw [code_reference width physical hword,code_budget] at result
  exact result

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) : Ready width (run width state).1.1 :=
  WordHashCommonBackendOwnedDecision.run_ready width code state ready

end DynamicLexBFS.WordHashCommonBackendOwnedSelectorCode
