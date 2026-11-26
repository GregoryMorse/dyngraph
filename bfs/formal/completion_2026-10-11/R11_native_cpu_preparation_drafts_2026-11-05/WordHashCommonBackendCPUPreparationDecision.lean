module
public import WordHashCommonBackendCPUPreparationTest
public import WordHashCommonBackendOwnedPreparationDecision

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPreparationDecision
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedPreparationDecision (Code reference)
open WordHashCommonBackendOwnedPreparationCode (instruction)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUOwnedArithmetic.run WordHashCommonBackendCPUWordRead.run WordHashCommonBackendCPUPreparationTest.run

def run (dataWidth : Nat) (destination requested limit : Word dataWidth) :
    (code : Code)→(state : Live dataWidth)→Valid dataWidth state→Live dataWidth × Option (Word dataWidth)
  | .none,state,_ => (state,none)
  | .some source,state,valid => let read:=WordHashCommonBackendCPUWordRead.run dataWidth source state valid; (read.1,some read.2)
  | .step op next,state,valid => run dataWidth destination requested limit next
    (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth (instruction destination requested limit op) state valid)
    (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth (instruction destination requested limit op) state valid)
  | .branch condition yes no,state,valid =>
    let tested:=WordHashCommonBackendCPUPreparationTest.run dataWidth condition state
    let nextValid:=WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid
    if tested.2 then run dataWidth destination requested limit yes tested.1 nextValid else run dataWidth destination requested limit no tested.1 nextValid

def charge (dataWidth : Nat) (destination requested limit : Word dataWidth) : (code : Code)→(state : Live dataWidth)→Valid dataWidth state→Nat
  | .none,_,_ => 0
  | .some source,state,_ => WordHashCommonBackendCPUWordRead.charge dataWidth source state
  | .step op next,state,valid => WordHashCommonBackendCPUOwnedArithmetic.charge dataWidth (instruction destination requested limit op) state+
    charge dataWidth destination requested limit next (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth (instruction destination requested limit op) state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth (instruction destination requested limit op) state valid)
  | .branch condition yes no,state,valid =>
    let tested:=WordHashCommonBackendCPUPreparationTest.run dataWidth condition state
    let nextValid:=WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid
    WordHashCommonBackendCPUPreparationTest.charge dataWidth condition state+
      (if tested.2 then charge dataWidth destination requested limit yes tested.1 nextValid else charge dataWidth destination requested limit no tested.1 nextValid)

def bound : Code→Nat
  | .none => 0
  | .some _ => 40
  | .step _ next => 192+bound next
  | .branch _ yes no => 197+max (bound yes) (bound no)

theorem correct_cost (dataWidth : Nat) (destination requested limit : Word dataWidth) (code : Code) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth destination requested limit code state valid).1 input (reference destination requested limit code physical).1 ∧
      (run dataWidth destination requested limit code state valid).2=(reference destination requested limit code physical).2 ∧
      charge dataWidth destination requested limit code state valid≤bound code := by
  induction code generalizing state view physical with
  | none => exact ⟨⟨view,bank,control,cache,owned⟩,rfl,Nat.le_refl 0⟩
  | some source =>
    have result:=WordHashCommonBackendCPUWordRead.correct_cost dataWidth source state valid view input physical bank control cache owned
    exact ⟨result.1,congrArg some result.2.1,result.2.2⟩
  | step op next ih =>
    have first:=WordHashCommonBackendCPUOwnedArithmetic.correct_cost dataWidth (instruction destination requested limit op) state valid view input physical bank control cache owned
    rw [WordHashCommonBackendOwnedPreparationCode.instruction_reference dataWidth destination requested limit op physical hword] at first
    obtain ⟨middle,b,c,k,o⟩:=first.1
    have tail:=ih (WordHashCommonBackendCPUOwnedArithmetic.run dataWidth (instruction destination requested limit op) state valid)
      (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth (instruction destination requested limit op) state valid)
      middle {physical with core:=WordHashPhysicalPreparation.execute destination requested limit op physical.core} b c k o
    exact ⟨tail.1,tail.2.1,Nat.add_le_add first.2 tail.2.2⟩
  | branch condition yes no ihy ihn =>
    have test:=WordHashCommonBackendCPUPreparationTest.correct_cost dataWidth condition state view input physical bank control cache owned
    obtain ⟨middle,b,c,k,o⟩:=test.1
    have hy:=ihy (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1 (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) middle physical b c k o
    have hn:=ihn (WordHashCommonBackendCPUPreparationTest.run dataWidth condition state).1 (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid) middle physical b c k o
    simp only [run,charge,reference,test.2.1]
    split
    · exact ⟨hy.1,hy.2.1,Nat.add_le_add test.2.2 (Nat.le_trans hy.2.2 (Nat.le_max_left _ _))⟩
    · exact ⟨hn.1,hn.2.1,Nat.add_le_add test.2.2 (Nat.le_trans hn.2.2 (Nat.le_max_right _ _))⟩

theorem valid_after (dataWidth : Nat) (destination requested limit : Word dataWidth) (code : Code) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (run dataWidth destination requested limit code state valid).1 := by
  induction code generalizing state with
  | none => exact valid
  | some source => exact WordHashCommonBackendCPUWordRead.valid_after dataWidth source state valid
  | step op next ih => exact ih _ (WordHashCommonBackendCPUOwnedArithmetic.valid_after dataWidth (instruction destination requested limit op) state valid)
  | branch condition yes no ihy ihn =>
    simp only [run]
    split
    · exact ihy _ (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid)
    · exact ihn _ (WordHashCommonBackendCPUPreparationTest.valid_after dataWidth condition state valid)

end DynamicLexBFS.WordHashCommonBackendCPUPreparationDecision
