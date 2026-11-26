module
public import WordHashCommonBackendOwnedPreparationCode
public import WordHashCommonBackendOwnedPreparationTest
public import WordHashCommonBackendOwnedWordRead

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedPreparationDecision
open WordHashLookupPacket (Word)
open WordHashInteriorPreparation (Instruction Test)
open WordHashInteriorUnlinkCost (Source)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

inductive Code where
  | none
  | some (source : Source)
  | step (instruction : Instruction) (next : Code)
  | branch (condition : Test) (yes no : Code)

def budget : Code→Nat
  | .none => 1
  | .some _ => 7
  | .step _ next => 25+budget next
  | .branch _ yes no => 26+max (budget yes) (budget no)

def run (width : Nat) (destination requested limit : Word width) : Code→State width→(State width×Option (Word width))×Nat
  | .none,state => ((state,none),1)
  | .some source,state =>
    let read:=WordHashCommonBackendOwnedWordRead.run width source state
    ((read.1.1,some read.1.2),read.2+1)
  | .step instruction next,state =>
    let changed:=WordHashCommonBackendOwnedArithmetic.run width
      (WordHashCommonBackendOwnedPreparationCode.instruction destination requested limit instruction) state
    let tail:=run width destination requested limit next changed.1
    (tail.1,changed.2+tail.2+1)
  | .branch condition yes no,state =>
    let tested:=WordHashCommonBackendOwnedPreparationTest.run width condition state
    let tail:=if tested.1.2 then run width destination requested limit yes tested.1.1
      else run width destination requested limit no tested.1.1
    (tail.1,tested.2+tail.2+1)

def reference {width : Nat} (destination requested limit : Word width) :
    Code→WordHashPhysicalControl.State width→WordHashPhysicalControl.State width×Option (Word width)
  | .none,physical => (physical,none)
  | .some source,physical => (physical,some (WordHashCommonBackendPairGuard.meaning source physical.core))
  | .step instruction next,physical => reference destination requested limit next
      {physical with core:=WordHashPhysicalPreparation.execute destination requested limit instruction physical.core}
  | .branch condition yes no,physical =>
    if WordHashPhysicalPreparation.test physical.core.store condition then
      reference destination requested limit yes physical else reference destination requested limit no physical

theorem run_correct_cost (width : Nat) (destination requested limit : Word width) (code : Code)
    (state : State width) (input : Input width) (physical : WordHashPhysicalControl.State width)
    (h : Rep state.current.control physical) (cache : Cache width state.current.control.bank.bank.backend)
    (owned : OwnedRep state input) (hword : 7<2^width) :
    Rep (run width destination requested limit code state).1.1.current.control (reference destination requested limit code physical).1 ∧
    Cache width (run width destination requested limit code state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width destination requested limit code state).1.1 input ∧
    (run width destination requested limit code state).1.2=(reference destination requested limit code physical).2 ∧
    (run width destination requested limit code state).2≤budget code := by
  induction code generalizing state physical with
  | none => exact ⟨h,cache,owned,rfl,Nat.le_refl 1⟩
  | some source =>
    have result:=WordHashCommonBackendOwnedWordRead.run_correct_cost width source state input physical h cache owned
    refine ⟨result.1,result.2.1,result.2.2.1,congrArg some result.2.2.2.1,?_⟩
    change (WordHashCommonBackendOwnedWordRead.run width source state).2+1≤7
    have bounded:=result.2.2.2.2;omega
  | step instruction next ih =>
    have changed:=WordHashCommonBackendOwnedArithmetic.run_correct_cost width
      (WordHashCommonBackendOwnedPreparationCode.instruction destination requested limit instruction) state input physical h cache owned
    rw [WordHashCommonBackendOwnedPreparationCode.instruction_reference width destination requested limit instruction physical hword] at changed
    have tail:=ih (WordHashCommonBackendOwnedArithmetic.run width
      (WordHashCommonBackendOwnedPreparationCode.instruction destination requested limit instruction) state).1
      {physical with core:=WordHashPhysicalPreparation.execute destination requested limit instruction physical.core}
      changed.1 changed.2.1 changed.2.2.1
    refine ⟨tail.1,tail.2.1,tail.2.2.1,tail.2.2.2.1,?_⟩
    change (WordHashCommonBackendOwnedArithmetic.run width
      (WordHashCommonBackendOwnedPreparationCode.instruction destination requested limit instruction) state).2+
      (run width destination requested limit next (WordHashCommonBackendOwnedArithmetic.run width
        (WordHashCommonBackendOwnedPreparationCode.instruction destination requested limit instruction) state).1).2+1≤25+budget next
    have first:=changed.2.2.2;have last:=tail.2.2.2.2;omega
  | branch condition yes no ihy ihn =>
    have tested:=WordHashCommonBackendOwnedPreparationTest.run_correct_cost width condition state input physical h cache owned
    have hy:=ihy (WordHashCommonBackendOwnedPreparationTest.run width condition state).1.1 physical
      tested.1 tested.2.1 tested.2.2.1
    have hn:=ihn (WordHashCommonBackendOwnedPreparationTest.run width condition state).1.1 physical
      tested.1 tested.2.1 tested.2.2.1
    have testCost:=tested.2.2.2.2
    unfold run reference
    dsimp only
    rw [tested.2.2.2.1]
    split
    · refine ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,?_⟩
      have tailCost:=hy.2.2.2.2;have bound:=Nat.le_max_left (budget yes) (budget no)
      change _+_+1≤26+max (budget yes) (budget no)
      omega
    · refine ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,?_⟩
      have tailCost:=hn.2.2.2.2;have bound:=Nat.le_max_right (budget yes) (budget no)
      change _+_+1≤26+max (budget yes) (budget no)
      omega

theorem run_ready (width : Nat) (destination requested limit : Word width) (code : Code)
    (state : State width) (ready : Ready width state) (hword : 7<2^width) :
    Ready width (run width destination requested limit code state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width destination requested limit code state input physical h cache owned hword
  exact ⟨result.2.1,input,(reference destination requested limit code physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedPreparationDecision
