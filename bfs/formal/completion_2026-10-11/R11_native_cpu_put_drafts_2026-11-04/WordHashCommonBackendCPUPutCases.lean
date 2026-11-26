module
public import WordHashCommonBackendCPUPairGuard
public import WordHashCommonBackendCPUBranchSequence
public import WordHashCommonBackendPutCases

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUPutCases
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def overwriteRun (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  let restored:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state
  let changed:=WordHashCommonBackendCPUBankMutation.overwrite dataWidth base restored hword
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (.finish true)) changed

def overwriteCharge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  let restored:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state
  let changed:=WordHashCommonBackendCPUBankMutation.overwrite dataWidth base restored hword
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .restore))) state.val).2+
    WordHashCommonBackendCPUBankMutation.overwriteCharge dataWidth base restored hword+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel (.finish true)))) changed.val).2

def overwriteBound {dataWidth : Nat} (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) : Nat :=
  (WordHashCommonROMNativeCall.allowance+55)+
    ((WordHashCommonROMNativeCall.allowance+295+WordHashCommonBackendCPULookupLoop.factor*
      (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode reference)).store).2)+
      448*WordHashInteriorKernelCost.overwriteInputsCode.length+(WordHashCommonROMNativeCall.allowance+55))+
    (WordHashCommonROMNativeCall.allowance+55)

def run (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  let checked:=WordHashCommonBackendCPUPairGuard.missing dataWidth state
  if checked.2 then
    let sized:=WordHashCommonBackendCPUPairGuard.room dataWidth checked.1
    if sized.2 then WordHashCommonBackendCPUBankMutation.insert dataWidth base sized.1
    else WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (.finish false)) sized.1
  else overwriteRun dataWidth base checked.1 hword

def charge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  let checked:=WordHashCommonBackendCPUPairGuard.missing dataWidth state
  if checked.2 then
    let sized:=WordHashCommonBackendCPUPairGuard.room dataWidth checked.1
    if sized.2 then WordHashCommonBackendCPUPairGuard.missingCharge dataWidth state+
      WordHashCommonBackendCPUPairGuard.roomCharge dataWidth checked.1+WordHashCommonBackendCPUBankMutation.insertCharge dataWidth base sized.1
    else WordHashCommonBackendCPUPairGuard.missingCharge dataWidth state+WordHashCommonBackendCPUPairGuard.roomCharge dataWidth checked.1+
      (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel (.finish false)))) sized.1.val).2
  else WordHashCommonBackendCPUPairGuard.missingCharge dataWidth state+overwriteCharge dataWidth base checked.1 hword

def afterBound {dataWidth : Nat} (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) : Nat :=
  if WordHashInteriorStore.test WordHashWordPut.missing reference.store then
    if WordHashInteriorStore.test WordHashWordPut.room reference.store then
      117+117+((WordHashCommonROMNativeCall.allowance+55)+448*WordHashInteriorKernelCost.putInputsCode.length+
        (WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+55))
    else 117+117+(WordHashCommonROMNativeCall.allowance+55)
  else 117+overwriteBound base reference

theorem overwrite_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (overwriteRun dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendPutCases.overwriteExpected base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ overwriteCharge dataWidth base state hword≤overwriteBound base reference := by
  unfold overwriteRun overwriteCharge
  dsimp only
  generalize restored_eq : WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state = restored
  generalize changed_eq : WordHashCommonBackendCPUBankMutation.overwrite dataWidth base restored hword = changed
  have returned:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.caller .restore) state logical reference represented original cache
  rw [restored_eq,WordHashCommonBackendCPUCoreCallback.caller_result] at returned
  obtain ⟨view,bank,core,cached,bounded⟩:=WordHashCommonBackendCPUBankMutation.overwrite_correct_cost dataWidth base restored hword
    (WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .restore) state.val logical)
    (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode reference) returned.1 returned.2.1 returned.2.2.1
  rw [changed_eq] at bank
  have finished:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.kernel (.finish true)) changed view _ bank core cached
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at finished
  exact ⟨WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.kernel (.finish true)) changed.val view,
    finished.1,finished.2.1,finished.2.2.1,Nat.add_le_add (Nat.add_le_add returned.2.2.2 bounded) finished.2.2.2⟩

theorem correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (run dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashCommonBackendPutCases.afterExpected base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧ charge dataWidth base state hword≤afterBound base reference := by
  have refusedCorrect (current : Live dataWidth) (view : WordHashCommonBackendOwnedCaller.State dataWidth)
      (target : WordHashPhysicalStack.State dataWidth) (bank : Rep dataWidth current.val.core.memory view)
      (core : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target)
      (cached : Cache dataWidth (backend dataWidth view)) :
      ∃ following, Rep dataWidth (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (.finish false)) current).val.core.memory following ∧
        WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalLoops.kernelRaw base.val (.finish false) target) ∧
        Cache dataWidth (backend dataWidth following) ∧
        (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel (.finish false)))) current.val).2≤WordHashCommonROMNativeCall.allowance+55 := by
    as_aux_lemma =>
      have actual:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.kernel (.finish false)) current view target bank core cached
      rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at actual
      exact ⟨WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.kernel (.finish false)) current.val view,actual⟩
  exact WordHashCommonBackendCPUBranchSequence.compose
    (fun (current : Live dataWidth) view=>Rep dataWidth current.val.core.memory view)
    (fun view (target : WordHashPhysicalStack.State dataWidth)=>WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth view) target)
    (fun view=>Cache dataWidth (backend dataWidth view))
    (WordHashCommonBackendCPUPairGuard.missing dataWidth) (WordHashCommonBackendCPUPairGuard.room dataWidth)
    (WordHashCommonBackendCPUBankMutation.insert dataWidth base)
    (WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel (.finish false)))
    (fun current=>overwriteRun dataWidth base current hword)
    (WordHashCommonBackendCPUPairGuard.missingCharge dataWidth) (WordHashCommonBackendCPUPairGuard.roomCharge dataWidth)
    (WordHashCommonBackendCPUBankMutation.insertCharge dataWidth base)
    (fun current=>(WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel (.finish false)))) current.val).2)
    (fun current=>overwriteCharge dataWidth base current hword)
    (fun target=>WordHashInteriorStore.test WordHashWordPut.missing target.store)
    (fun target=>WordHashInteriorStore.test WordHashWordPut.room target.store)
    (WordHashCommonBackendCPUBankMutation.inserted base) (WordHashPhysicalLoops.kernelRaw base.val (.finish false))
    (WordHashCommonBackendPutCases.overwriteExpected base)
    (fun _=>117) (fun _=>117)
    (fun _=>(WordHashCommonROMNativeCall.allowance+55)+448*WordHashInteriorKernelCost.putInputsCode.length+
      (WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+55))
    (fun _=>WordHashCommonROMNativeCall.allowance+55) (overwriteBound base)
    (WordHashCommonBackendCPUPairGuard.missing_correct_cost dataWidth)
    (WordHashCommonBackendCPUPairGuard.room_correct_cost dataWidth)
    (WordHashCommonBackendCPUBankMutation.insert_correct_cost dataWidth base)
    refusedCorrect (fun current view target bank core cached=>overwrite_correct_cost dataWidth base current hword view target bank core cached)
    state logical reference represented original cache

theorem stored_reference (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (run dataWidth base state hword).val.core.memory
      (WordHashCommonBackendPutCases.afterExpected base reference) := by
  obtain ⟨following,bank,core,_,_⟩:=correct_cost dataWidth base state hword logical reference represented original cache
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ following bank _ core

end DynamicLexBFS.WordHashCommonBackendCPUPutCases
