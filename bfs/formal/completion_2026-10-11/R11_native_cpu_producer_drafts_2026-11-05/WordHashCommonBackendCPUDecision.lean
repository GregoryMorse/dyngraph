module
public import WordHashCommonBackendCPUOwnedGuard
public import WordHashCommonBackendOwnedDecision

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUDecision
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedDecision (Code reference)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInputRuntime (Valid)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedArithmetic.run WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUOwnedGuard.run

def run (dataWidth : Nat) : (code : Code)→(state : Live dataWidth)→Valid dataWidth state→Live dataWidth × Option (Word dataWidth)
  | .none,state,_ => (state,none)
  | .some source,state,valid =>
    let read:=WordHashCommonBackendCPUWordRead.run dataWidth source state valid
    (read.1,some read.2)
  | .step op next,state,valid =>
    run dataWidth next (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid)
  | .branch left right comparison yes no,state,valid =>
    let tested:=WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state
    let nextValid:=WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth left right comparison state valid
    if tested.2 then run dataWidth yes tested.1 nextValid else run dataWidth no tested.1 nextValid

def charge (dataWidth : Nat) : (code : Code)→(state : Live dataWidth)→Valid dataWidth state→Nat
  | .none,_,_ => 0
  | .some source,state,_ => WordHashCommonBackendCPUWordRead.charge dataWidth source state
  | .step op next,state,valid => WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth op state+
    charge dataWidth next (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid)
  | .branch left right comparison yes no,state,valid =>
    let tested:=WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state
    let nextValid:=WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth left right comparison state valid
    WordHashCommonBackendCPUOwnedGuard.charge dataWidth left right comparison state+
      (if tested.2 then charge dataWidth yes tested.1 nextValid else charge dataWidth no tested.1 nextValid)

def bound : Code→Nat
  | .none => 0
  | .some _ => 40
  | .step _ next => 192+bound next
  | .branch _ _ _ yes no => 117+max (bound yes) (bound no)

theorem correct_cost (dataWidth : Nat) (code : Code) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) :
    Result dataWidth (run dataWidth code state valid).1 input (reference code physical).1 ∧
      (run dataWidth code state valid).2=(reference code physical).2 ∧ charge dataWidth code state valid≤bound code := by
  induction code generalizing state view physical with
  | none => exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.le_refl 0⟩
  | some source =>
    have result:=WordHashCommonBackendCPUWordRead.correct_cost dataWidth source state valid view input physical bank control cache owned
    exact ⟨result.1,congrArg some result.2.1,result.2.2⟩
  | step op next ih =>
    have first:=WordHashCommonBackendCPUOwnedArithmetic.correct_cost dataWidth op state valid view input physical bank control cache owned
    obtain ⟨middle,b,c,k,o⟩:=first.1
    have tail:=ih (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth op state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth op state valid) middle
      (WordHashCommonBackendOwnedArithmetic.reference op physical) b c k o
    exact ⟨tail.1,tail.2.1,Nat.add_le_add first.2 tail.2.2⟩
  | branch left right comparison yes no ihy ihn =>
    have test:=WordHashCommonBackendCPUOwnedGuard.correct_cost dataWidth left right comparison state view input physical bank control cache owned
    obtain ⟨middle,b,c,k,o⟩:=test.1
    have hy:=ihy (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth left right comparison state valid) middle physical b c k o
    have hn:=ihn (WordHashCommonBackendCPUOwnedGuard.run dataWidth left right comparison state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth left right comparison state valid) middle physical b c k o
    simp only [run,charge,reference,test.2.1]
    split
    · exact ⟨hy.1,hy.2.1,Nat.add_le_add test.2.2 (Nat.le_trans hy.2.2 (Nat.le_max_left _ _))⟩
    · exact ⟨hn.1,hn.2.1,Nat.add_le_add test.2.2 (Nat.le_trans hn.2.2 (Nat.le_max_right _ _))⟩

theorem valid_after (dataWidth : Nat) (code : Code) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth code state valid).1 := by
  obtain ⟨view,bank,cache,input,physical,control,owned⟩:=valid
  exact WordHashCommonBackendCPUInputRuntime.valid_of_result dataWidth _ input _
    (correct_cost dataWidth code state ⟨view,bank,cache,input,physical,control,owned⟩ view input physical bank control cache owned).1

end DynamicLexBFS.WordHashCommonBackendCPUDecision
