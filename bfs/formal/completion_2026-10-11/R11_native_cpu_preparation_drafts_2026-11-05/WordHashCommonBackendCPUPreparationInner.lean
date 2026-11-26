module
public import WordHashCommonBackendCPUPreparationFinish
public import WordHashCommonBackendOwnedPreparationInner

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPreparationInner
open WordHashLookupPacket (Word)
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
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUTargetChoice.run WordHashCommonBackendCPUPreparationFinish.run
  WordHashCommonBackendCPUOwnedGuard.run WordHashCommonBackendCPUFrameReturn.run WordHashCommonBackendCPUOwnedFrame.run

def selected (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUTargetChoice.run dataWidth state valid
def later (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUPreparationFinish.run dataWidth limit supply (selected dataWidth state valid).2 (selected dataWidth state valid).1
    (WordHashCommonBackendCPUTargetChoice.valid_after dataWidth state valid)

def laterCharge (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  WordHashCommonBackendCPUTargetChoice.charge dataWidth state valid+
    WordHashCommonBackendCPUPreparationFinish.charge dataWidth limit supply (selected dataWidth state valid).2 (selected dataWidth state valid).1
      (WordHashCommonBackendCPUTargetChoice.valid_after dataWidth state valid)
def laterBound : Nat := WordHashCommonBackendCPUTargetChoice.bound+WordHashCommonBackendCPUPreparationFinish.bound

theorem later_correct_cost (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (later dataWidth limit supply state valid).1 input (WordHashCommonBackendOwnedPreparationInner.laterReference limit supply physical).1 ∧
      (later dataWidth limit supply state valid).2=(WordHashCommonBackendOwnedPreparationInner.laterReference limit supply physical).2 ∧ laterCharge dataWidth limit supply state valid≤laterBound := by
  have choice:=WordHashCommonBackendCPUTargetChoice.correct_cost dataWidth state valid view input physical bank control cache owned hword
  obtain ⟨middle,b,c,k,o⟩:=choice.1
  have finish:=WordHashCommonBackendCPUPreparationFinish.correct_cost dataWidth limit supply (selected dataWidth state valid).2 (selected dataWidth state valid).1
    (WordHashCommonBackendCPUTargetChoice.valid_after dataWidth state valid) middle input (WordHashCommonBackendOwnedTarget.reference physical).1 b c k o hword
  have chosenValue : (selected dataWidth state valid).2=(WordHashCommonBackendOwnedTarget.reference physical).2 := choice.2.1
  have sameReference : WordHashCommonBackendOwnedPreparationFinish.reference limit supply (selected dataWidth state valid).2
      (WordHashCommonBackendOwnedTarget.reference physical).1=WordHashCommonBackendOwnedPreparationInner.laterReference limit supply physical := by
    rw [chosenValue]
    rfl
  rw [sameReference] at finish
  exact ⟨finish.1,finish.2.1,Nat.add_le_add choice.2.2 finish.2.2⟩

theorem later_valid (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (later dataWidth limit supply state valid).1 :=
  WordHashCommonBackendCPUPreparationFinish.valid_after dataWidth limit supply (selected dataWidth state valid).2 (selected dataWidth state valid).1
    (WordHashCommonBackendCPUTargetChoice.valid_after dataWidth state valid)

def tested (dataWidth : Nat) (state : Live dataWidth) := WordHashCommonBackendCPUOwnedGuard.run dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state
def continueRun (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  let nextValid:=WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid
  if (tested dataWidth state).2 then WordHashCommonBackendCPUFrameReturn.run dataWidth false (tested dataWidth state).1 nextValid
  else later dataWidth limit supply (tested dataWidth state).1 nextValid

def continueCharge (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  let nextValid:=WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid
  WordHashCommonBackendCPUOwnedGuard.charge dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state+
    (if (tested dataWidth state).2 then WordHashCommonBackendCPUFrameReturn.charge dataWidth false (tested dataWidth state).1 nextValid
      else laterCharge dataWidth limit supply (tested dataWidth state).1 nextValid)
def continueBound : Nat := 117+max 600 laterBound

theorem continue_correct_cost (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (continueRun dataWidth limit supply state valid).1 input (WordHashCommonBackendOwnedPreparationInner.continueReference limit supply physical).1 ∧
      (continueRun dataWidth limit supply state valid).2=(WordHashCommonBackendOwnedPreparationInner.continueReference limit supply physical).2 ∧ continueCharge dataWidth limit supply state valid≤continueBound := by
  have test:=WordHashCommonBackendCPUOwnedGuard.correct_cost dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=test.1
  have yes:=WordHashCommonBackendCPUFrameReturn.correct_cost dataWidth false (tested dataWidth state).1
    (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid) middle input physical b c k o
  have no:=later_correct_cost dataWidth limit supply (tested dataWidth state).1
    (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid) middle input physical b c k o hword
  have chosen : (tested dataWidth state).2=WordHashCommonBackendOwnedPreparationInner.condition physical := test.2.1
  cases flag : (tested dataWidth state).2 with
  | false =>
    have same : WordHashCommonBackendOwnedPreparationInner.continueReference limit supply physical=WordHashCommonBackendOwnedPreparationInner.laterReference limit supply physical := by
      unfold WordHashCommonBackendOwnedPreparationInner.continueReference
      rw [←chosen,flag]
      rfl
    rw [same]
    simp only [continueRun,continueCharge,flag,Bool.false_eq_true,ite_false]
    exact ⟨no.1,no.2.1,Nat.add_le_add test.2.2 (Nat.le_trans no.2.2 (Nat.le_max_right _ _))⟩
  | true =>
    have same : WordHashCommonBackendOwnedPreparationInner.continueReference limit supply physical=(physical,some (WordHashFlatABI.view physical.core.store).frame) := by
      unfold WordHashCommonBackendOwnedPreparationInner.continueReference
      rw [←chosen,flag]
      rfl
    rw [same]
    simp only [continueRun,continueCharge,flag,ite_true]
    exact ⟨yes.1,yes.2.1,Nat.add_le_add test.2.2 (Nat.le_trans yes.2.2 (Nat.le_max_left _ _))⟩

theorem continue_valid (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :
    Valid dataWidth (continueRun dataWidth limit supply state valid).1 := by
  have generic {S T : Type} (P : S→Prop) (flag : Bool) (yes no : S×T) (hy : P yes.1) (hn : P no.1) : P (if flag then yes else no).1 := by
    as_aux_lemma => cases flag <;> assumption
  exact generic (Valid dataWidth) (tested dataWidth state).2
    (WordHashCommonBackendCPUFrameReturn.run dataWidth false (tested dataWidth state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid))
    (later dataWidth limit supply (tested dataWidth state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid))
    (WordHashCommonBackendCPUFrameReturn.valid_after dataWidth false (tested dataWidth state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid))
    (later_valid dataWidth limit supply (tested dataWidth state).1
      (WordHashCommonBackendCPUOwnedGuard.valid_after dataWidth (.register (.frame .current .tag)) (.literal 1) .equal state valid))

def normalized (dataWidth : Nat) (state : Live dataWidth) (valid : Valid dataWidth state) := WordHashCommonBackendCPUOwnedFrame.run dataWidth .normalize state valid
def run (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  continueRun dataWidth limit supply (normalized dataWidth state valid) (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth .normalize state valid)

def charge (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) :=
  (WordHashCommonBackendCPUOwnedFrame.profile dataWidth .normalize state valid).2+
    continueCharge dataWidth limit supply (normalized dataWidth state valid) (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth .normalize state valid)
def bound : Nat := WordHashCommonROMNativeCall.allowance+1960+continueBound

theorem correct_cost (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state)
    (view : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory view) (control : WordHashCommonBackendControlState.Rep view.current.control physical)
    (cache : Cache dataWidth (backend dataWidth view)) (owned : OwnedRep view input) (hword : 7<2^dataWidth) :
    Result dataWidth (run dataWidth limit supply state valid).1 input (WordHashCommonBackendOwnedPreparationInner.reference limit supply input physical).1 ∧
      (run dataWidth limit supply state valid).2=(WordHashCommonBackendOwnedPreparationInner.reference limit supply input physical).2 ∧ charge dataWidth limit supply state valid≤bound := by
  have normalize:=WordHashCommonBackendCPUOwnedFrame.correct_cost dataWidth .normalize state valid view input physical bank control cache owned
  obtain ⟨middle,b,c,k,o⟩:=normalize.1
  have result:=continue_correct_cost dataWidth limit supply (normalized dataWidth state valid) (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth .normalize state valid)
    middle input (WordHashCommonBackendOwnedFrame.reference .normalize input physical) b c k o hword
  exact ⟨result.1,result.2.1,Nat.add_le_add normalize.2 result.2.2⟩

theorem valid_after (dataWidth : Nat) (limit : Word dataWidth) (supply : Option (Word dataWidth)) (state : Live dataWidth) (valid : Valid dataWidth state) : Valid dataWidth (run dataWidth limit supply state valid).1 :=
  continue_valid dataWidth limit supply (normalized dataWidth state valid) (WordHashCommonBackendCPUOwnedFrame.valid_after dataWidth .normalize state valid)

end DynamicLexBFS.WordHashCommonBackendCPUPreparationInner
