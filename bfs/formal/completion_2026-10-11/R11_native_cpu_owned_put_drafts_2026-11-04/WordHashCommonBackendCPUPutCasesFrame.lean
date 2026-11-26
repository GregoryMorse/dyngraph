module
public import WordHashCommonBackendCPUPutMutationFrame

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPutCasesFrame
open WordHashLookupPacket (Word)
open WordHashCommonBackendOwnedCaller (State)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendCPUUnlinkLeaves (Stable)
open WordHashCommonBackendCPULookupRound (Live)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout WordHashCommonROMLayout.budget
  WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity WordHashCommonPlanCatalogue.capacity
  WordHashCommonROMNativeCall.allowance WordHashCommonBackendCPUUnlinkLeaves.frame

theorem overwrite_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPutCases.overwriteRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendPutCases.overwriteExpected base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUPutCases.overwriteCharge dataWidth base state hword≤WordHashCommonBackendCPUPutCases.overwriteBound base reference := by
  obtain ⟨first,b,c,k,s,_⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.caller .restore) state logical reference bank core cache
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at c
  obtain ⟨second,sb,sc,sk,ss,_⟩:=WordHashCommonBackendCPUPutMutationFrame.overwrite_correct_cost dataWidth base
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state) hword first _ b c k
  obtain ⟨following,fb,fc,fk,fs,_⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.kernel (.finish true))
    (WordHashCommonBackendCPUBankMutation.overwrite dataWidth base (WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state) hword)
    second _ sb sc sk
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at fc
  have old:=WordHashCommonBackendCPUPutCases.overwrite_correct_cost dataWidth base state hword logical reference bank core cache
  exact ⟨following,fb,fc,fk,fs.trans (ss.trans s),old.choose_spec.2.2.2⟩

attribute [local irreducible] WordHashCommonBackendCPUPairGuard.missing WordHashCommonBackendCPUPairGuard.room
  WordHashCommonBackendCPUBankMutation.insert WordHashCommonBackendCPUPutCases.overwriteRun

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : State dataWidth) (reference : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth state.val.core.memory logical)
    (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference) (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following,Rep dataWidth (WordHashCommonBackendCPUPutCases.run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendPutCases.afterExpected base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ Stable dataWidth logical following ∧
      WordHashCommonBackendCPUPutCases.charge dataWidth base state hword≤WordHashCommonBackendCPUPutCases.afterBound base reference := by
  have actual:=WordHashCommonBackendCPUBranchSequence.compose
    (fun (current : Live dataWidth) view=>Rep dataWidth current.val.core.memory view)
    (fun view (target : WordHashPhysicalStack.State dataWidth)=>WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target)
    (fun view=>Cache dataWidth (backend dataWidth view) ∧ Stable dataWidth logical view)
    (WordHashCommonBackendCPUPairGuard.missing dataWidth) (WordHashCommonBackendCPUPairGuard.room dataWidth)
    (WordHashCommonBackendCPUBankMutation.insert dataWidth base)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (.finish false)))
    (fun current=>WordHashCommonBackendCPUPutCases.overwriteRun dataWidth base current hword)
    (WordHashCommonBackendCPUPairGuard.missingCharge dataWidth) (WordHashCommonBackendCPUPairGuard.roomCharge dataWidth)
    (WordHashCommonBackendCPUBankMutation.insertCharge dataWidth base)
    (fun current=>(WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel (.finish false)))) current.val).2)
    (fun current=>WordHashCommonBackendCPUPutCases.overwriteCharge dataWidth base current hword)
    (fun target=>WordHashInteriorStore.test WordHashWordPut.missing target.store)
    (fun target=>WordHashInteriorStore.test WordHashWordPut.room target.store)
    (WordHashCommonBackendCPUBankMutation.inserted base) (WordHashPhysicalLoops.kernelRaw base.val (.finish false))
    (WordHashCommonBackendPutCases.overwriteExpected base)
    (fun _=>117) (fun _=>117)
    (fun _=>(WordHashCommonROMNativeCall.allowance+55)+448*WordHashInteriorKernelCost.putInputsCode.length+
      (WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+55))
    (fun _=>WordHashCommonROMNativeCall.allowance+55) (WordHashCommonBackendCPUPutCases.overwriteBound base)
    (by
      intro current view target b c k
      obtain ⟨following,fb,fc,fk,fs,flag,cost⟩:=WordHashCommonBackendCPUPutMutationFrame.missing_correct_cost dataWidth current view target b c k.1
      exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,flag,cost⟩)
    (by
      intro current view target b c k
      obtain ⟨following,fb,fc,fk,fs,flag,cost⟩:=WordHashCommonBackendCPUPutMutationFrame.room_correct_cost dataWidth current view target b c k.1
      exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,flag,cost⟩)
    (by
      intro current view target b c k
      obtain ⟨following,fb,fc,fk,fs,cost⟩:=WordHashCommonBackendCPUPutMutationFrame.insert_correct_cost dataWidth base current view target b c k.1
      exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,cost⟩)
    (by
      intro current view target b c k
      obtain ⟨following,fb,fc,fk,fs,cost⟩:=WordHashCommonBackendCPUFrameLeaves.callback_correct_cost dataWidth (.kernel (.finish false)) current view target b c k.1
      rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at fc
      exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,cost⟩)
    (by
      intro current view target b c k
      obtain ⟨following,fb,fc,fk,fs,cost⟩:=overwrite_correct_cost dataWidth base current hword view target b c k.1
      exact ⟨following,fb,fc,⟨fk,fs.trans k.2⟩,cost⟩)
    state logical reference bank core ⟨cache,rfl⟩
  obtain ⟨following,b,c,k,cost⟩:=actual
  exact ⟨following,b,c,k.1,k.2,cost⟩

end DynamicLexBFS.WordHashCommonBackendCPUPutCasesFrame
