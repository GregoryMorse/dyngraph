module
public import WordHashCommonBackendOwnedDecision
public import WordHashPhysicalLifecycle

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedBirthChoiceCode
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedDecision (Code)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def destination : Code := .branch (.register (.parameter .salt)) (.literal 1) .equal (.some (.literal 1)) (.some (.literal 0))
def source : Code := .branch (.register (.argument .live)) (.literal 1) .equal (.some (.literal 1)) (.some (.literal 0))

def code : Code :=
  .branch (.register (.argument .start)) (.literal 1) .equal .none
    (.branch (.register (.parameter .bits)) (.literal 1) .equal destination
      (.branch (.register (.argument .live)) (.register (.argument .capacity)) .equal .none source))

def reference {width : Nat} (physical : WordHashPhysicalControl.State width) :
    WordHashPhysicalControl.State width×Option (Word width) :=
  (physical,(WordHashInteriorLifecycle.choose physical.core.store).map (WordHashFlatControl.flag width))

theorem code_reference (width : Nat) (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    WordHashCommonBackendOwnedDecision.reference code physical=reference physical := by
  have one:=WordHashLookupPacket.word_value width 1 (by omega : 1<2^width)
  simp only [code,destination,source,WordHashCommonBackendOwnedDecision.reference,reference,
    WordHashCommonBackendGuard.reference,WordHashCommonBackendPairGuard.meaning,
    WordHashInteriorUnlinkCost.read,WordHashPhysicalStack.snapshot,WordHashInteriorLifecycle.choose,
    WordHashInteriorLifecycle.test,one]
  repeat' first | rfl | (split <;> try simp_all [WordHashFlatControl.flag])

theorem code_budget : WordHashCommonBackendOwnedDecision.budget code=71 := by decide

def run (width : Nat) (state : State width) : (State width×Option (Word width))×Nat :=
  WordHashCommonBackendOwnedDecision.run width code state

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width state).1.1.current.control physical ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧
    (run width state).1.2=(WordHashInteriorLifecycle.choose physical.core.store).map (WordHashFlatControl.flag width) ∧
    (run width state).2≤71 := by
  have result:=WordHashCommonBackendOwnedDecision.run_correct_cost width code state input physical h cache owned
  rw [code_reference width physical hword,code_budget] at result
  exact result

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) : Ready width (run width state).1.1 :=
  WordHashCommonBackendOwnedDecision.run_ready width code state ready

end DynamicLexBFS.WordHashCommonBackendOwnedBirthChoiceCode
