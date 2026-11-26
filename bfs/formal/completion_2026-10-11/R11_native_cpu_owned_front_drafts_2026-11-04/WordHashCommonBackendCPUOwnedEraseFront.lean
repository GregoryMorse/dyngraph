module
public import WordHashCommonBackendCPUOwnedFrames

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUOwnedEraseFront
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State OwnedRep)
open WordHashCallerIngress (Input)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUOwnedFrames (Result)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPULookupLoop.factor

theorem queried_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUQuery.run dataWidth base state hword) input {physical with core:=WordHashPhysicalKernels.query base.val physical.core} ∧
      WordHashCommonBackendCPUQuery.charge dataWidth base state hword≤WordHashCommonROMNativeCall.allowance+295+
        WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val physical.core).store).2 := by
  obtain ⟨following,b,c,k,s,bounded⟩:=WordHashCommonBackendCPUQueryFrame.query_correct_cost dataWidth base state hword logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,bounded⟩

theorem searched_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUEraseFront.searchedRun dataWidth base state hword) input {physical with core:=WordHashPhysicalErase.searched base.val physical.core} ∧
      (WordHashCommonBackendCPUEraseFront.searchedProfile dataWidth base state hword).2≤WordHashCommonROMNativeCall.allowance+743+
        WordHashCommonBackendCPULookupLoop.factor*(WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val
          (WordHashPhysicalStack.run base.val WordHashInteriorEraseCost.originalCode physical.core)).store).2 := by
  obtain ⟨following,b,c,k,s,bounded⟩:=WordHashCommonBackendCPUQueryFrame.searched_correct_cost dataWidth base state hword logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,bounded⟩

theorem located_correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUEraseLocation.run dataWidth state) input {physical with core:=WordHashPhysicalErase.located physical.core} ∧
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendEraseStages.locationProgram dataWidth)) state.val).2≤112 := by
  obtain ⟨following,b,c,k,s,bounded⟩:=WordHashCommonBackendCPUEraseLocation.correct_cost dataWidth state logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,bounded⟩

theorem loaded_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUEraseFront.loadedRun dataWidth state) input {physical with core:=WordHashPhysicalErase.loaded base.val physical.core} ∧
      (WordHashCommonBackendCPUEraseFront.loadedProfile dataWidth state).2≤WordHashCommonROMNativeCall.allowance+167 := by
  obtain ⟨following,b,c,k,s,bounded⟩:=WordHashCommonBackendCPUEraseFront.loaded_correct_cost dataWidth base state logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,bounded⟩

theorem missing_correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUEraseGuards.missing dataWidth state).1 input physical ∧
      (WordHashCommonBackendCPUEraseGuards.missing dataWidth state).2=WordHashInteriorStore.test WordHashWordErase.missing physical.core.store ∧
      WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state≤117 := by
  obtain ⟨following,b,c,k,s,flag,bounded⟩:=WordHashCommonBackendCPUEraseGuards.missing_correct_cost dataWidth state logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,flag,bounded⟩

theorem load_missing_correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).1 input physical ∧
      (WordHashCommonBackendCPUEraseGuards.loadMissing dataWidth state).2=WordHashInteriorStore.test WordHashWordErase.loadMissing physical.core.store ∧
      WordHashCommonBackendCPUPairGuard.charge dataWidth (.register (.packet false .nodeTag)) (.literal 0) .equal state≤117 := by
  obtain ⟨following,b,c,k,s,flag,bounded⟩:=WordHashCommonBackendCPUEraseGuards.load_missing_correct_cost dataWidth state logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,flag,bounded⟩

theorem last_correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : State dataWidth) (input : Input dataWidth) (physical : WordHashPhysicalControl.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (control : WordHashCommonBackendControlState.Rep logical.current.control physical)
    (cache : Cache dataWidth (backend dataWidth logical)) (owned : OwnedRep logical input) :
    Result dataWidth (WordHashCommonBackendCPUEraseLast.run dataWidth state).1 input physical ∧
      (WordHashCommonBackendCPUEraseLast.run dataWidth state).2=WordHashPhysicalErase.isLast physical.core ∧
      (WordHashCommonBackendCPUEraseLast.profile dataWidth state.val).2≤173 := by
  obtain ⟨following,b,c,k,s,flag,bounded⟩:=WordHashCommonBackendCPUEraseLast.correct_cost dataWidth state logical physical.core bank control.1 cache
  exact ⟨WordHashCommonBackendCPUOwnedFrames.lift dataWidth _ logical following input physical _ control owned b c k s,flag,bounded⟩

end DynamicLexBFS.WordHashCommonBackendCPUOwnedEraseFront
