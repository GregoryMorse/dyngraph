module
public import WordHashCommonBackendOwnedArithmetic
public import WordHashCommonBackendOwnedWordRead
public import WordHashCommonBackendOwnedEraseGuards

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendOwnedDecision
open WordHashLookupPacket (Word)
open WordHashInteriorUnlinkCost (Source)
open WordHashCommonBackendRegisterArithmetic (Op)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCommonBackendOwnedInput (Ready)
open WordHashCommonBackendControlState (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCallerIngress (Input)

inductive Code where
  | none
  | some (source : Source)
  | step (op : Op) (next : Code)
  | branch (left right : Source) (comparison : WordHashCommonPrimitive.Comparison) (yes no : Code)

def budget : Code→Nat
  | .none => 1
  | .some _ => 7
  | .step _ next => 25+budget next
  | .branch _ _ _ yes no => 16+max (budget yes) (budget no)

def run (width : Nat) : Code→State width→(State width×Option (Word width))×Nat
  | .none,state => ((state,none),1)
  | .some source,state =>
    let read:=WordHashCommonBackendOwnedWordRead.run width source state
    ((read.1.1,some read.1.2),read.2+1)
  | .step op next,state =>
    let changed:=WordHashCommonBackendOwnedArithmetic.run width op state
    let tail:=run width next changed.1
    (tail.1,changed.2+tail.2+1)
  | .branch left right comparison yes no,state =>
    let tested:=WordHashCommonBackendOwnedEraseGuards.guard width left right comparison state
    let tail:=if tested.1.2 then run width yes tested.1.1 else run width no tested.1.1
    (tail.1,tested.2+tail.2+1)

def reference {width : Nat} : Code→WordHashPhysicalControl.State width→WordHashPhysicalControl.State width×Option (Word width)
  | .none,physical => (physical,none)
  | .some source,physical => (physical,some (WordHashCommonBackendPairGuard.meaning source physical.core))
  | .step op next,physical => reference next (WordHashCommonBackendOwnedArithmetic.reference op physical)
  | .branch left right comparison yes no,physical =>
    if WordHashCommonBackendGuard.reference comparison
        (WordHashCommonBackendPairGuard.meaning left physical.core) (WordHashCommonBackendPairGuard.meaning right physical.core)
      then reference yes physical else reference no physical

theorem run_correct_cost (width : Nat) (code : Code) (state : State width) (input : Input width)
    (physical : WordHashPhysicalControl.State width) (h : Rep state.current.control physical)
    (cache : Cache width state.current.control.bank.bank.backend) (owned : OwnedRep state input) :
    Rep (run width code state).1.1.current.control (reference code physical).1 ∧
    Cache width (run width code state).1.1.current.control.bank.bank.backend ∧
    OwnedRep (run width code state).1.1 input ∧
    (run width code state).1.2=(reference code physical).2 ∧ (run width code state).2≤budget code := by
  induction code generalizing state physical with
  | none => exact ⟨h,cache,owned,rfl,Nat.le_refl 1⟩
  | some source =>
    have result:=WordHashCommonBackendOwnedWordRead.run_correct_cost width source state input physical h cache owned
    refine ⟨result.1,result.2.1,result.2.2.1,congrArg some result.2.2.2.1,?_⟩
    change (WordHashCommonBackendOwnedWordRead.run width source state).2+1≤7
    have bounded:=result.2.2.2.2;omega
  | step op next ih =>
    have changed:=WordHashCommonBackendOwnedArithmetic.run_correct_cost width op state input physical h cache owned
    have tail:=ih (WordHashCommonBackendOwnedArithmetic.run width op state).1
      (WordHashCommonBackendOwnedArithmetic.reference op physical) changed.1 changed.2.1 changed.2.2.1
    refine ⟨tail.1,tail.2.1,tail.2.2.1,tail.2.2.2.1,?_⟩
    change (WordHashCommonBackendOwnedArithmetic.run width op state).2+
      (run width next (WordHashCommonBackendOwnedArithmetic.run width op state).1).2+1≤25+budget next
    have first:=changed.2.2.2;have last:=tail.2.2.2.2;omega
  | branch left right comparison yes no ihy ihn =>
    have tested:=WordHashCommonBackendOwnedEraseGuards.guard_correct_cost width left right comparison state input physical h cache owned
    have hy:=ihy (WordHashCommonBackendOwnedEraseGuards.guard width left right comparison state).1.1 physical
      tested.1 tested.2.1 tested.2.2.1
    have hn:=ihn (WordHashCommonBackendOwnedEraseGuards.guard width left right comparison state).1.1 physical
      tested.1 tested.2.1 tested.2.2.1
    have testCost:=tested.2.2.2.2
    unfold run reference
    dsimp only
    rw [tested.2.2.2.1]
    split
    · refine ⟨hy.1,hy.2.1,hy.2.2.1,hy.2.2.2.1,?_⟩
      have tailCost:=hy.2.2.2.2;have bound:=Nat.le_max_left (budget yes) (budget no)
      change _+_+1≤16+max (budget yes) (budget no)
      omega
    · refine ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,?_⟩
      have tailCost:=hn.2.2.2.2;have bound:=Nat.le_max_right (budget yes) (budget no)
      change _+_+1≤16+max (budget yes) (budget no)
      omega

theorem run_ready (width : Nat) (code : Code) (state : State width) (ready : Ready width state) :
    Ready width (run width code state).1.1 := by
  obtain ⟨cache,input,physical,h,owned⟩:=ready
  have result:=run_correct_cost width code state input physical h cache owned
  exact ⟨result.2.1,input,(reference code physical).1,result.1,result.2.2.1⟩

end DynamicLexBFS.WordHashCommonBackendOwnedDecision
