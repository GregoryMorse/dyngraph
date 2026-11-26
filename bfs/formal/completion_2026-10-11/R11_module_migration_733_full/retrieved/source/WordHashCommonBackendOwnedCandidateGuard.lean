module
public import WordHashCommonBackendOwnedEraseGuards
public import WordHashPhysicalProducer

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedCandidateGuard
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

def join {S : Type} (low high : (S×Bool)×Nat) : (S×Bool)×Nat :=
  ((high.1.1,low.1.2 && high.1.2),low.2+high.2+1)

theorem join_fields {S : Type} (low high : (S×Bool)×Nat) :
    (join low high).1.1=high.1.1 ∧ (join low high).1.2=(low.1.2 && high.1.2) ∧
      (join low high).2=low.2+high.2+1 := ⟨rfl,rfl,rfl⟩

def run (width : Nat) (state : State width) : (State width×Bool)×Nat :=
  let low:=WordHashCommonBackendOwnedEraseGuards.guard width (.literal 1) (.register (.argument .start)) .less state
  let high:=WordHashCommonBackendOwnedEraseGuards.guard width (.register (.argument .start)) (.literal width) .less low.1.1
  join low high

theorem run_fields (width : Nat) (state : State width) :
    let low:=WordHashCommonBackendOwnedEraseGuards.guard width (.literal 1) (.register (.argument .start)) .less state
    let high:=WordHashCommonBackendOwnedEraseGuards.guard width (.register (.argument .start)) (.literal width) .less low.1.1
    (run width state).1.1=high.1.1 ∧ (run width state).1.2=(low.1.2 && high.1.2) ∧
      (run width state).2=low.2+high.2+1 :=
  join_fields
    (WordHashCommonBackendOwnedEraseGuards.guard width (.literal 1) (.register (.argument .start)) .less state)
    (WordHashCommonBackendOwnedEraseGuards.guard width (.register (.argument .start)) (.literal width) .less
      (WordHashCommonBackendOwnedEraseGuards.guard width (.literal 1) (.register (.argument .start)) .less state).1.1)

theorem flags_congr (a b c d : Bool) (first : a=c) (last : b=d) : (a && b)=(c && d) := by
  cases first;cases last;rfl

theorem coupled (width : Nat) (low high : (State width×Bool)×Nat) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (lowFlag highFlag : Bool)
    (represented : Rep high.1.1.current.control physical)
    (cached : Cache width high.1.1.current.control.bank.bank.backend) (copied : OwnedRep high.1.1 input)
    (firstFlag : low.1.2=lowFlag) (lastFlag : high.1.2=highFlag) (firstCost : low.2≤15) (lastCost : high.2≤15) :
    Rep high.1.1.current.control physical ∧ Cache width high.1.1.current.control.bank.bank.backend ∧
    OwnedRep high.1.1 input ∧ (low.1.2 && high.1.2)=(lowFlag && highFlag) ∧ low.2+high.2+1≤31 := by
  refine ⟨represented,cached,copied,flags_congr _ _ _ _ firstFlag lastFlag,?_⟩
  omega

theorem run_correct_cost (width : Nat) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width state).1.1.current.control physical ∧
    Cache width (run width state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width state).1.1 input ∧
    (run width state).1.2=WordHashInteriorCandidate.valid physical.core.store ∧ (run width state).2≤31 := by
  have low:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width (.literal 1) (.register (.argument .start)) .less
    state input physical h cache owned
  have high:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width (.register (.argument .start)) (.literal width) .less
    (WordHashCommonBackendOwnedEraseGuards.guard width (.literal 1) (.register (.argument .start)) .less state).1.1
    input physical low.1 low.2.1 low.2.2.1
  have result:=coupled width
    (WordHashCommonBackendOwnedEraseGuards.guard width (.literal 1) (.register (.argument .start)) .less state)
    (WordHashCommonBackendOwnedEraseGuards.guard width (.register (.argument .start)) (.literal width) .less
      (WordHashCommonBackendOwnedEraseGuards.guard width (.literal 1) (.register (.argument .start)) .less state).1.1)
    input physical
    (WordHashCommonBackendGuard.reference .less
      (WordHashCommonBackendPairGuard.meaning (.literal 1) physical.core)
      (WordHashCommonBackendPairGuard.meaning (.register (.argument .start)) physical.core))
    (WordHashCommonBackendGuard.reference .less
      (WordHashCommonBackendPairGuard.meaning (.register (.argument .start)) physical.core)
      (WordHashCommonBackendPairGuard.meaning (.literal width) physical.core))
    high.1 high.2.1 high.2.2.1 low.2.2.2.1 high.2.2.2.1 low.2.2.2.2 high.2.2.2.2
  have fields:=run_fields width state
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [fields.1];exact result.1
  · rw [fields.1];exact result.2.1
  · rw [fields.1];exact result.2.2.1
  · rw [fields.2.1];exact result.2.2.2.1
  · rw [fields.2.2];exact result.2.2.2.2

theorem run_ready (width : Nat) (state : State width) (ready : Ready width state) :
    Ready width (run width state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width state input physical h cache owned
  exact ⟨result.2.1,input,physical,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedCandidateGuard
