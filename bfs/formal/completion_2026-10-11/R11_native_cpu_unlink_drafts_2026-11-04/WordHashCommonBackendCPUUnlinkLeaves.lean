module
public import WordHashCommonBackendCPUBankPut
public import WordHashCommonBackendUnlinkAdvanceProof

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUUnlinkLeaves
open WordHashLookupPacket (Word word)
open WordHashCommonLayout (width)
open WordHashCommonROMLayout (layout budget)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPULookupRound (Live)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

def frame (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  (logical.current.limit,logical.current.control.counters,logical.current.control.bank.depth,
    logical.current.control.bank.bank.incoming,logical.owned)
def Stable (dataWidth : Nat) (before following : WordHashCommonBackendOwnedCaller.State dataWidth) : Prop :=
  frame dataWidth following=frame dataWidth before
def Marked (dataWidth : Nat) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (flag : Bool) : Prop :=
  (backend dataWidth logical).machine.core.registers .tag=word (width (layout dataWidth budget)) (if flag then 1 else 0)

theorem guard_ready (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPURoundRuntime.guard dataWidth location 0 .equal state.val).1 := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=WordHashCommonBackendCPUGuard.ready dataWidth location 0 .equal state.val logical bank reference core cache
  rw [WordHashCommonBackendCPURoundRuntime.guard_erasure] at actual
  exact ⟨WordHashCommonBackendCPUGuard.after dataWidth location 0 .equal logical,reference,actual.1,actual.2.1,actual.2.2.2.1⟩

def guard (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : Live dataWidth) : Live dataWidth × Bool :=
  let result:=WordHashCommonBackendCPURoundRuntime.guard dataWidth location 0 .equal state.val
  (⟨result.1,guard_ready dataWidth location state⟩,result.2)
def guardCharge (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUGuard.profile dataWidth location 0 .equal state.val).2

theorem guard_correct_cost (dataWidth : Nat) (location : WordHashCallerIR.Location) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (guard dataWidth location state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (guard dataWidth location state).2=WordHashCommonBackendGuard.reference .equal
        (reference.store.registers location) (word dataWidth 0) ∧ guardCharge dataWidth location state≤77 := by
  have actual:=WordHashCommonBackendCPUGuard.ready dataWidth location 0 .equal state.val logical bank reference core cache
  rw [WordHashCommonBackendCPURoundRuntime.guard_erasure] at actual
  exact ⟨WordHashCommonBackendCPUGuard.after dataWidth location 0 .equal logical,
    actual.1,actual.2.1,actual.2.2.2.1,rfl,actual.2.2.2.2.1,actual.2.2.2.2.2⟩

theorem pair_correct_cost (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (WordHashCommonBackendCPUPairGuard.run dataWidth left right .equal state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (WordHashCommonBackendCPUPairGuard.run dataWidth left right .equal state).2=
        WordHashCommonBackendGuard.reference .equal (WordHashCommonBackendPairGuard.meaning left reference) (WordHashCommonBackendPairGuard.meaning right reference) ∧
      WordHashCommonBackendCPUPairGuard.charge dataWidth left right .equal state≤117 := by
  have actual:=WordHashCommonBackendCPUPairGuard.profile_ready dataWidth left right .equal state.val logical reference bank core cache
  rw [WordHashCommonBackendCPUPairGuard.erasure] at actual
  exact ⟨WordHashCommonBackendCPUPairGuard.after dataWidth left right logical,actual.1,actual.2.1,actual.2.2.1,rfl,actual.2.2.2.1,actual.2.2.2.2⟩

theorem tag_ready (dataWidth : Nat) (flag : Bool) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPURoundRuntime.write dataWidth .tag (if flag then 1 else 0) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=WordHashCommonBackendCPUControlLiteral.write_ready dataWidth .tag (if flag then 1 else 0) state.val logical bank reference core cache
  rw [WordHashCommonBackendCPURoundRuntime.write_erasure] at actual
  exact ⟨WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag (if flag then 1 else 0) logical,reference,actual.1,actual.2.1,actual.2.2.1⟩

def tag (dataWidth : Nat) (flag : Bool) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPURoundRuntime.write dataWidth .tag (if flag then 1 else 0) state.val,tag_ready dataWidth flag state⟩
def tagCharge (dataWidth : Nat) (flag : Bool) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUControlLiteral.write dataWidth .tag (if flag then 1 else 0) state.val).2

theorem tag_correct_cost (dataWidth : Nat) (flag : Bool) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (tag dataWidth flag state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ Marked dataWidth following flag ∧ tagCharge dataWidth flag state≤8 := by
  have actual:=WordHashCommonBackendCPUControlLiteral.write_ready dataWidth .tag (if flag then 1 else 0) state.val logical bank reference core cache
  rw [WordHashCommonBackendCPURoundRuntime.write_erasure] at actual
  exact ⟨WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .tag (if flag then 1 else 0) logical,
    actual.1,actual.2.1,actual.2.2.1,rfl,
    WordHashCommonBackendCPUControlLiteral.write_register dataWidth .tag (if flag then 1 else 0) logical,actual.2.2.2⟩

theorem kernel_correct_cost (dataWidth : Nat) (base : Word dataWidth) (kernel : WordHashBankFootprint.Kernel) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel kernel) state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.kernel base.val kernel reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel kernel))) state.val).2≤WordHashCommonROMNativeCall.allowance+55 := by
  have actual:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.kernel kernel) state logical reference bank core cache
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base,WordHashCommonBackendUnlinkAdvanceProof.kernel_eq dataWidth base] at actual
  exact ⟨WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.kernel kernel) state.val logical,actual.1,actual.2.1,actual.2.2.1,rfl,actual.2.2.2⟩

def continueAfter (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (logical : WordHashCommonBackendOwnedCaller.State dataWidth) :=
  WordHashCommonBackendCPUInstructionSequence.after dataWidth base (.kernel .unlinkMove) .decrementFuel True.intro
    (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported state).val
    (WordHashCommonBackendCPUCoreList.after dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported logical)

theorem continue_profile_ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    Rep dataWidth (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val).1.core.memory
      (continueAfter dataWidth base state logical) ∧
    WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth (continueAfter dataWidth base state logical)) (WordHashUnlinkMachine.continueLoaded base.val reference) ∧
    Cache dataWidth (backend dataWidth (continueAfter dataWidth base state logical)) ∧
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val).2≤WordHashCommonROMNativeCall.allowance+2295 := by
  let pushed:=WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported state
  let view:=WordHashCommonBackendCPUCoreList.after dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported logical
  let target:=WordHashPhysicalStack.run base.val WordHashInteriorUnlinkCost.pushCode reference
  have first:=WordHashCommonBackendCPUCoreList.correct_cost dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported state logical reference bank core cache
  have next:=WordHashCommonBackendCPUInstructionSequence.ready dataWidth base (.kernel .unlinkMove) .decrementFuel True.intro
    pushed.val view first.1 target first.2.1 first.2.2.1
  have same : {target with store:=(WordHashCommonSource.reference (WordHashCommonFamily.source (.kernel .unlinkMove)) target.store).1}=
      WordHashUnlinkMachine.kernel base.val .unlinkMove target :=
    (WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base .unlinkMove target).trans
      (WordHashCommonBackendUnlinkAdvanceProof.kernel_eq dataWidth base .unlinkMove target)
  rw [same] at next
  have executed : WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val=
      let first:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
        (WordHashCommonBackendStackLists.compile dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported)) state.val
      let last:=WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.sequence (.callback (.kernel .unlinkMove))
        (WordHashCommonBackendStackCode.instruction dataWidth base .decrementFuel True.intro))) first.1
      (last.1,first.2+last.2) := rfl
  rw [executed]
  dsimp only
  rw [WordHashCommonBackendCPUCoreList.erasure dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported state]
  refine ⟨next.1,next.2.1,next.2.2.2.1,?_⟩
  have firstBound : (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base WordHashInteriorUnlinkCost.pushCode WordHashCommonBackendUnlinkLocal.push_supported)) state.val).2≤1792 := first.2.2.2
  have lastBound:=next.2.2.2.2
  dsimp only [pushed] at lastBound
  omega

theorem continue_ready (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth
      (WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val) := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=continue_profile_ready dataWidth base state logical reference bank core cache
  rw [WordHashCommonBackendCPUTargetRuntime.erasure] at actual
  exact ⟨continueAfter dataWidth base state logical,WordHashUnlinkMachine.continueLoaded base.val reference,actual.1,actual.2.1,actual.2.2.1⟩

def continueRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  ⟨WordHashCommonBackendCPUTargetRuntime.run (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val,
    continue_ready dataWidth base state⟩
def continueCharge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Nat :=
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val).2

theorem continue_erasure (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) :
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (WordHashCommonBackendUnlinkLocal.continueProgram dataWidth base)) state.val).1=
      (continueRun dataWidth base state).val := WordHashCommonBackendCPUTargetRuntime.erasure _ _

theorem continue_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (continueRun dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashUnlinkMachine.continueLoaded base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ continueCharge dataWidth base state≤WordHashCommonROMNativeCall.allowance+2295 := by
  have liftFrame (view : WordHashCommonBackendOwnedCaller.State dataWidth) (next : WordHashCommonBackendMachine.State dataWidth) :
      frame dataWidth (WordHashCommonBackendCPUFields.lift dataWidth view next)=frame dataWidth view := by
    as_aux_lemma => rfl
  have machineFrame (view : WordHashCommonBackendOwnedCaller.State dataWidth)
      (next : WordHashCommonMetadataMachine.State (layout dataWidth budget)) :
      frame dataWidth (WordHashCommonBackendCPUPrimitive.lift view next)=frame dataWidth view := by
    as_aux_lemma => rfl
  have preserved : Stable dataWidth logical (continueAfter dataWidth base state logical) := by
    unfold Stable continueAfter WordHashCommonBackendCPUInstructionSequence.after
    rw [liftFrame,WordHashCommonBackendCPUCallbackContinuation.logicalAfter,machineFrame,
      WordHashCommonBackendCPUCoreList.after,liftFrame]
  have actual:=continue_profile_ready dataWidth base state logical reference bank core cache
  rw [continue_erasure] at actual
  generalize view_eq : continueAfter dataWidth base state logical = following at actual preserved
  exact ⟨following,actual.1,actual.2.1,actual.2.2.1,preserved,actual.2.2.2⟩

theorem test_ready (dataWidth : Nat) (state : Live dataWidth) :
    WordHashCommonBackendCPULookupRound.Ready dataWidth (WordHashCommonBackendCPURoundRuntime.test dataWidth state.val).1 := by
  obtain ⟨logical,reference,bank,core,cache⟩:=state.property
  have actual:=WordHashCommonBackendCPUControlLiteral.test_ready dataWidth state.val logical bank reference core cache
  rw [WordHashCommonBackendCPURoundRuntime.test_erasure] at actual
  exact ⟨WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .next 0 logical,reference,actual.1,actual.2.1,actual.2.2.1⟩

def test (dataWidth : Nat) (state : Live dataWidth) : Live dataWidth × Bool :=
  let result:=WordHashCommonBackendCPURoundRuntime.test dataWidth state.val
  (⟨result.1,test_ready dataWidth state⟩,result.2)
def testCharge (dataWidth : Nat) (state : Live dataWidth) : Nat := (WordHashCommonBackendCPUControlLiteral.test dataWidth state.val).2

theorem test_correct_cost (dataWidth : Nat) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (test dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (test dataWidth state).2=decide (((backend dataWidth logical).machine.core.registers .tag).val=0) ∧ testCharge dataWidth state≤13 := by
  have actual:=WordHashCommonBackendCPUControlLiteral.test_ready dataWidth state.val logical bank reference core cache
  rw [WordHashCommonBackendCPURoundRuntime.test_erasure] at actual
  exact ⟨WordHashCommonBackendCPUControlLiteral.afterWrite dataWidth .next 0 logical,
    actual.1,actual.2.1,actual.2.2.1,rfl,actual.2.2.2.1,actual.2.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUUnlinkLeaves
