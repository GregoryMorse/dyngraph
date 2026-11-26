module
public import WordHashCommonBackendOwnedWordRead
public import WordHashCommonBackendOwnedEraseGuards
public import WordHashPhysicalProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCandidateView
open WordHashLookupPacket (Word word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)
open WordHashResidentProducer (Made)

def flag (width : Nat) (state : State width) :=
  WordHashCommonBackendOwnedEraseGuards.guard width (.register (.argument .live)) (.literal 1) .equal state

def run (width : Nat) (state : State width) : (State width×Option (Made width))×Nat :=
  let tested:=flag width state
  let bits:=WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .bits)) tested.1.1
  let salt:=WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt)) bits.1.1
  let capacity:=WordHashCommonBackendOwnedWordRead.run width (.register (.argument .initialized)) salt.1.1
  ((capacity.1.1,if tested.1.2 then some (⟨bits.1.2,salt.1.2⟩,capacity.1.2) else none),tested.2+bits.2+salt.2+capacity.2+1)

theorem flag_reference (width : Nat) (physical : WordHashPhysicalControl.State width) (hword : 7<2^width) :
    WordHashCommonBackendGuard.reference .equal
      (WordHashCommonBackendPairGuard.meaning (.register (.argument .live)) physical.core)
      (WordHashCommonBackendPairGuard.meaning (.literal 1) physical.core)=
        decide ((physical.core.store.registers (.argument .live)).val=1) := by
  change decide ((physical.core.store.registers (.argument .live)).val=(word width 1).val)=_
  rw [WordHashLookupPacket.word_value width 1 (by omega)]

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width state).1.1.current.control physical ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧
    (run width state).1.2=WordHashInteriorCandidate.view physical.core.store ∧ (run width state).2≤34 := by
  have tested:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width (.register (.argument .live)) (.literal 1) .equal
    state input physical h cache owned
  have bits:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.parameter .bits))
    (flag width state).1.1 input physical tested.1 tested.2.1 tested.2.2.1
  have salt:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.parameter .salt))
    (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .bits)) (flag width state).1.1).1.1
    input physical bits.1 bits.2.1 bits.2.2.1
  have capacity:=WordHashCommonBackendOwnedWordRead.run_correct_cost width (.register (.argument .initialized))
    (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt))
      (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .bits)) (flag width state).1.1).1.1).1.1
    input physical salt.1 salt.2.1 salt.2.2.1
  refine ⟨capacity.1,capacity.2.1,capacity.2.2.1,?_,?_⟩
  · have testedFlag : (flag width state).1.2=decide ((physical.core.store.registers (.argument .live)).val=1) :=
      tested.2.2.2.1.trans (flag_reference width physical hword)
    unfold run
    dsimp only
    rw [testedFlag,bits.2.2.2.1,salt.2.2.2.1,capacity.2.2.2.1]
    simp only [WordHashInteriorCandidate.view,decide_eq_true_eq,WordHashCommonBackendPairGuard.meaning,WordHashInteriorUnlinkCost.read,WordHashPhysicalStack.snapshot]
  · have a : (flag width state).2≤15 := tested.2.2.2.2
    have b:=bits.2.2.2.2;have c:=salt.2.2.2.2;have d:=capacity.2.2.2.2
    change (flag width state).2+
      (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .bits)) (flag width state).1.1).2+
      (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt))
        (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .bits)) (flag width state).1.1).1.1).2+
      (WordHashCommonBackendOwnedWordRead.run width (.register (.argument .initialized))
        (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .salt))
          (WordHashCommonBackendOwnedWordRead.run width (.register (.parameter .bits)) (flag width state).1.1).1.1).1.1).2+1≤34
    omega

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state input physical h cache owned hword
  exact ⟨result.2.1,input,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCandidateView
