module
public import WordHashCommonBackendCPUEraseLocation

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUEraseFront
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)

def saveRun (dataWidth : Nat) (base : Word dataWidth) (again : Bool) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreList.run dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state

def saveProfile (dataWidth : Nat) (base : Word dataWidth) (again : Bool) (state : Live dataWidth) : Live dataWidth × Nat :=
  (saveRun dataWidth base again state,
    (WordHashCommonBackendCPUResume.listProfile dataWidth base (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state).2)

def searchedRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUQuery.run dataWidth base
    (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state) hword

def searchedProfile (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth × Nat :=
  let original:=WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state
  (searchedRun dataWidth base state hword,
    (WordHashCommonBackendCPUResume.listProfile dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state).2+
    WordHashCommonBackendCPUQuery.charge dataWidth base original hword)

def loadedRun (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth :=
  WordHashCommonBackendCPUCoreCallback.run dataWidth .eraseTail (WordHashCommonBackendCPUEraseLocation.run dataWidth state)

def loadedProfile (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Nat :=
  (loadedRun dataWidth state,
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendEraseStages.locationProgram dataWidth)) state.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback .eraseTail))
      (WordHashCommonBackendCPUEraseLocation.run dataWidth state).val).2)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor
  WordHashCommonBackendCPUQuery.run WordHashCommonBackendCPUQuery.charge

theorem save_correct_cost (dataWidth : Nat) (base : Word dataWidth) (again : Bool) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (saveRun dataWidth base again state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalStack.run base.val (WordHashPhysicalErase.savedCode again) reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ (saveProfile dataWidth base again state).2≤1792 := by
  obtain ⟨following,b,c,k,s,bounded⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base
    (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) state logical reference bank core cache
  have same_runtime : (fun current : Live dataWidth=>WordHashCommonBackendCPUCoreList.run dataWidth base
      (WordHashPhysicalErase.savedCode again) (WordHashPhysicalErase.saved_only again) current)=saveRun dataWidth base again := by
    as_aux_lemma => unfold saveRun;rfl
  rw [congrFun same_runtime state] at b
  have numeric : 448*(WordHashPhysicalErase.savedCode again).length=1792 := by cases again <;> rfl
  rw [numeric] at bounded
  exact ⟨following,b,c,k,s,bounded⟩

theorem searched_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (searchedRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalErase.searched base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ (searchedProfile dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+743+
        WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode reference)).store).2 := by
  unfold searchedProfile searchedRun
  dsimp only
  generalize original_eq : WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state=original
  have first:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base
    WordHashInteriorEraseCost.originalCode (by repeat' constructor) state logical reference bank core cache
  rw [original_eq] at first
  obtain ⟨view,b,c,k,_,firstBound⟩:=first
  obtain ⟨following,fb,fc,fk,queryBound⟩:=WordHashCommonBackendCPUQuery.correct_cost dataWidth base original hword
    view (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode reference) b c k
  have same_reference : (fun current : WordHashPhysicalStack.State dataWidth=>WordHashPhysicalKernels.query base.val
      (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode current))=WordHashPhysicalErase.searched base.val := by
    as_aux_lemma => unfold WordHashPhysicalErase.searched;rfl
  rw [congrFun same_reference reference] at fc
  refine ⟨following,fb,fc,fk,?_⟩
  change (WordHashCommonBackendCPUResume.listProfile dataWidth base WordHashInteriorEraseCost.originalCode (by repeat' constructor) state).2≤448 at firstBound
  have summed (a b allowance tail : Nat) (first : a≤448) (second : b≤allowance+295+tail) : a+b≤allowance+743+tail := by
    as_aux_lemma => omega
  exact summed _ _ _ _ firstBound queryBound

theorem tail_reference (dataWidth : Nat) (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) :
    WordHashCommonBackendCPUCoreCallback.expected .eraseTail reference=
      WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorErase.tailCode) reference := by
  rw [WordHashCommonBackendCPUCoreCallback.expected,WordHashCommonBackendEraseStages.tail_store,WordHashPhysicalStack.execute_eq_direct]
  rfl

theorem loaded_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (loadedRun dataWidth state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalErase.loaded base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (loadedProfile dataWidth state).2≤WordHashCommonROMNativeCall.allowance+167 := by
  obtain ⟨middle,b,c,k,s,locationBound⟩:=WordHashCommonBackendCPUEraseLocation.correct_cost dataWidth state logical reference bank core cache
  obtain ⟨following,fb,fc,fk,fs,tailBound⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth .eraseTail
    (WordHashCommonBackendCPUEraseLocation.run dataWidth state) middle (WordHashPhysicalErase.located reference) b c k
  rw [tail_reference dataWidth base] at fc
  have same_runtime : (fun current : Live dataWidth=>WordHashCommonBackendCPUCoreCallback.run dataWidth .eraseTail
      (WordHashCommonBackendCPUEraseLocation.run dataWidth current))=loadedRun dataWidth := by
    as_aux_lemma => unfold loadedRun;rfl
  rw [congrFun same_runtime state] at fb
  have same_reference : (fun current : WordHashPhysicalStack.State dataWidth=>WordHashPhysicalStack.execute base.val (.wordCode WordHashInteriorErase.tailCode)
      (WordHashPhysicalErase.located current))=WordHashPhysicalErase.loaded base.val := by
    as_aux_lemma => unfold WordHashPhysicalErase.loaded;rfl
  rw [congrFun same_reference reference] at fc
  refine ⟨following,fb,fc,fk,fs.trans s,?_⟩
  change _+_≤_
  have summed (a b allowance : Nat) (first : a≤112) (second : b≤allowance+55) : a+b≤allowance+167 := by
    as_aux_lemma => omega
  exact summed _ _ _ locationBound tailBound

end DynamicLexBFS.WordHashCommonBackendCPUEraseFront
