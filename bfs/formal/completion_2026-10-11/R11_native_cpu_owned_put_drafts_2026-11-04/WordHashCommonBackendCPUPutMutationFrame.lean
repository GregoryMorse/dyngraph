module
public import WordHashCommonBackendCPUOwnedSingleErase

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPutMutationFrame
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendBankMutation (overwrite_supported insert_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance

theorem pair_correct_cost (dataWidth : Nat) (left right : WordHashInteriorUnlinkCost.Source) (comparison : WordHashCommonPrimitive.Comparison)
    (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPairGuard.run dataWidth left right comparison state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (WordHashCommonBackendCPUPairGuard.run dataWidth left right comparison state).2=
        WordHashCommonBackendGuard.reference comparison (WordHashCommonBackendPairGuard.meaning left reference) (WordHashCommonBackendPairGuard.meaning right reference) ∧
      WordHashCommonBackendCPUPairGuard.charge dataWidth left right comparison state≤117 := by
  have actual:=WordHashCommonBackendCPUPairGuard.profile_ready dataWidth left right comparison state.val logical reference bank core cache
  rw [WordHashCommonBackendCPUPairGuard.erasure] at actual
  exact ⟨WordHashCommonBackendCPUPairGuard.after dataWidth left right logical,actual.1,actual.2.1,actual.2.2.1,rfl,actual.2.2.2.1,actual.2.2.2.2⟩

theorem missing_correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPairGuard.missing dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (WordHashCommonBackendCPUPairGuard.missing dataWidth state).2=WordHashInteriorStore.test WordHashWordPut.missing reference.store ∧
      WordHashCommonBackendCPUPairGuard.missingCharge dataWidth state≤117 := by
  have actual:=pair_correct_cost dataWidth (.register (.packet false .answerTag)) (.literal 0) .equal state logical reference bank core cache
  rw [WordHashCommonBackendBankGuard.missing_meaning] at actual
  exact actual

theorem room_correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (bank : Rep dataWidth state.val.core.memory logical) (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPairGuard.room dataWidth state).1.val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) reference ∧ Cache dataWidth (backend dataWidth following) ∧
      Stable dataWidth logical following ∧ (WordHashCommonBackendCPUPairGuard.room dataWidth state).2=WordHashInteriorStore.test WordHashWordPut.room reference.store ∧
      WordHashCommonBackendCPUPairGuard.roomCharge dataWidth state≤117 := by
  have actual:=pair_correct_cost dataWidth (.register (.context .live)) (.register (.context .capacity)) .less state logical reference bank core cache
  rw [WordHashCommonBackendBankGuard.room_meaning] at actual
  exact actual

theorem overwrite_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUBankMutation.overwrite dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.overwrite base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUBankMutation.overwriteCharge dataWidth base state hword≤
        (WordHashCommonROMNativeCall.allowance+295+WordHashCommonBackendCPULookupLoop.factor*
          (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val reference).store).2)+
        448*WordHashInteriorKernelCost.overwriteInputsCode.length+(WordHashCommonROMNativeCall.allowance+55) := by
  unfold WordHashCommonBackendCPUBankMutation.overwrite
  dsimp only
  generalize queried_eq : WordHashCommonBackendCPUQuery.run dataWidth base state hword = queried
  obtain ⟨middle,b,c,k,s,_⟩:=WordHashCommonBackendCPUQueryFrame.query_correct_cost dataWidth base state hword logical reference bank core cache
  rw [queried_eq] at b
  have changed:=WordHashCommonBackendCPUCorePipeline.correct_cost dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported (.kernel .overwrite)
    queried middle (WordHashPhysicalKernels.query base.val reference) b c k
  have expected:=changed.2.1
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at expected
  have sameRun : (fun current : Live dataWidth=>WordHashCommonBackendCPUCorePipeline.run dataWidth base WordHashInteriorKernelCost.overwriteInputsCode
      overwrite_supported (.kernel .overwrite) current)=
      (fun current=>WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .overwrite)
        (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported current)) := by
    as_aux_lemma => rfl
  have actualBank:=changed.1
  rw [congrFun sameRun queried] at actualBank
  have sameReference : (fun target : WordHashPhysicalStack.State dataWidth=>WordHashPhysicalLoops.kernelRaw base.val .overwrite
      (WordHashPhysicalStack.run base.val WordHashInteriorKernelCost.overwriteInputsCode (WordHashPhysicalKernels.query base.val target)))=
      WordHashPhysicalKernels.overwrite base.val := by
    as_aux_lemma => rfl
  rw [congrFun sameReference reference] at expected
  have stable (current : Live dataWidth) (view : State dataWidth) : Stable dataWidth view
      (WordHashCommonBackendCPUCorePipeline.after dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported (.kernel .overwrite) current view) := by
    as_aux_lemma =>
      unfold WordHashCommonBackendCPUCorePipeline.after
      exact (WordHashCommonBackendCPUFrameLeaves.callback_stable dataWidth (.kernel .overwrite)
        (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported current).val
        (WordHashCommonBackendCPUCoreList.after dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported view)).trans
        (WordHashCommonBackendCPUResumeLeaves.list_stable dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported view)
  obtain ⟨_,_,_,_,cost⟩:=WordHashCommonBackendCPUBankMutation.overwrite_correct_cost dataWidth base state hword logical reference bank core cache
  exact ⟨_,actualBank,expected,changed.2.2.1,(stable queried middle).trans s,cost⟩

theorem insert_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUBankMutation.insert dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendCPUBankMutation.inserted base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUBankMutation.insertCharge dataWidth base state≤(WordHashCommonROMNativeCall.allowance+55)+
        448*WordHashInteriorKernelCost.putInputsCode.length+(WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+55) := by
  obtain ⟨first,b,c,k,s,_⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller .restore) state logical reference bank core cache
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at c
  obtain ⟨second,sb,sc,sk,ss,_⟩:=WordHashCommonBackendCPUResumeLeaves.list_correct_cost dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state) first _ b c k
  obtain ⟨third,tb,tc,tk,ts,_⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.kernel .insert)
    (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported
      (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state)) second _ sb sc sk
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at tc
  obtain ⟨following,fb,fc,fk,fs,_⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.kernel .flag)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .insert)
      (WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported
        (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state))) third _ tb tc tk
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at fc
  have old:=WordHashCommonBackendCPUBankMutation.insert_correct_cost dataWidth base state logical reference bank core cache
  exact ⟨following,fb,fc,fk,fs.trans (ts.trans (ss.trans s)),old.choose_spec.2.2.2⟩

theorem payload_correct_cost (dataWidth : Nat) (state : Live dataWidth) (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (value : Word dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical))
    (payload : WordHashCommonBackendCPUPayload.Payload dataWidth state.val value) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPayload.run dataWidth state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalCaller.write (.argument .live) value reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧ WordHashCommonBackendCPUPayload.charge dataWidth state≤31 := by
  have actual:=WordHashCommonBackendCPUPayload.profile_ready dataWidth state.val logical reference value bank core cache
    (WordHashCommonBackendCPUPayload.payload_from_memory dataWidth state.val logical value bank payload)
  rw [WordHashCommonBackendCPUPayload.erasure] at actual
  exact ⟨WordHashCommonBackendCPUPayload.after dataWidth logical,actual.1,actual.2.1,actual.2.2.1,rfl,actual.2.2.2⟩

end DynamicLexBFS.WordHashCommonBackendCPUPutMutationFrame
