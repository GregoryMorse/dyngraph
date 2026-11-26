module
public import WordHashCommonBackendCPUCoreCallback
public import WordHashCommonBackendCPUCorePipeline
public import WordHashCommonBackendCPUQueryPipeline

@[expose] public section

set_option autoImplicit false
namespace DynamicLexBFS.WordHashCommonBackendCPUBankMutation
open WordHashLookupPacket (Word)
open WordHashCommonBackendCPULookupRound (Live)
open WordHashCommonBackendCPUFields (backend)
open WordHashCommonBackendCPUInstructions (Rep)
open WordHashCommonBackendRepresentation (Cache)
open WordHashCommonBackendBankMutation (overwrite_supported insert_supported)

attribute [local irreducible] WordHashCommonLayout.width WordHashCommonROMLayout.layout
  WordHashCommonROMLayout.budget WordHashCommonFamily.codeCapacity WordHashCommonFamily.scratchCapacity
  WordHashCommonPlanCatalogue.capacity WordHashCommonROMNativeCall.allowance

def overwrite (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Live dataWidth :=
  let searched:=WordHashCommonBackendCPUQuery.run dataWidth base state hword
  let inputs:=WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported searched
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .overwrite) inputs

def overwriteCharge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth) : Nat :=
  let searched:=WordHashCommonBackendCPUQuery.run dataWidth base state hword
  let inputs:=WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported searched
  WordHashCommonBackendCPUQuery.charge dataWidth base state hword+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported)) searched.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel .overwrite))) inputs.val).2

def insert (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Live dataWidth :=
  let restored:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state
  let inputs:=WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported restored
  let planted:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .insert) inputs
  WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .flag) planted

def insertCharge (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) : Nat :=
  let restored:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state
  let inputs:=WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported restored
  let planted:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .insert) inputs
  (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.caller .restore))) state.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile
      (WordHashCommonBackendStackLists.compile dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported)) restored.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel .insert))) inputs.val).2+
    (WordHashCommonBackendCPUTarget.execute (WordHashCommonBackendCPUTarget.compile (.callback (.kernel .flag))) planted.val).2

def inserted {dataWidth : Nat} (base : Word dataWidth) (reference : WordHashPhysicalStack.State dataWidth) :=
  WordHashPhysicalLoops.kernelRaw base.val .flag (WordHashPhysicalLoops.kernelRaw base.val .insert
    (WordHashPhysicalStack.run base.val WordHashInteriorKernelCost.putInputsCode
      (WordHashPhysicalCaller.raw WordHashCallerIR.restoreCode reference)))

theorem overwrite_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (overwrite dataWidth base state hword).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (WordHashPhysicalKernels.overwrite base.val reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      overwriteCharge dataWidth base state hword≤
        (WordHashCommonROMNativeCall.allowance+295+WordHashCommonBackendCPULookupLoop.factor*
          (WordHashInteriorLookup.profile (WordHashPhysicalKernels.prepareQuery base.val reference).store).2)+
        448*WordHashInteriorKernelCost.overwriteInputsCode.length+(WordHashCommonROMNativeCall.allowance+55) := by
  unfold overwrite overwriteCharge
  dsimp only
  generalize searched_eq : WordHashCommonBackendCPUQuery.run dataWidth base state hword = searched
  obtain ⟨view,bank,core,cached,bounded⟩:=WordHashCommonBackendCPUQuery.correct_cost
    dataWidth base state hword logical reference represented original cache
  rw [searched_eq] at bank
  have actual:=WordHashCommonBackendCPUCorePipeline.correct_cost dataWidth base
    WordHashInteriorKernelCost.overwriteInputsCode overwrite_supported (.kernel .overwrite) searched
    view (WordHashPhysicalKernels.query base.val reference) bank core cached
  have changed:=actual.2.1
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at changed
  refine ⟨WordHashCommonBackendCPUCorePipeline.after dataWidth base WordHashInteriorKernelCost.overwriteInputsCode
    overwrite_supported (.kernel .overwrite) searched view,actual.1,changed,actual.2.2.1,?_⟩
  rw [Nat.add_assoc,Nat.add_assoc]
  exact Nat.add_le_add bounded actual.2.2.2

theorem insert_correct_cost (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    ∃ following, Rep dataWidth (insert dataWidth base state).val.core.memory following ∧
      WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth following) (inserted base reference) ∧
      Cache dataWidth (backend dataWidth following) ∧
      insertCharge dataWidth base state≤(WordHashCommonROMNativeCall.allowance+55)+
        448*WordHashInteriorKernelCost.putInputsCode.length+(WordHashCommonROMNativeCall.allowance+55)+(WordHashCommonROMNativeCall.allowance+55) := by
  let restored:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.caller .restore) state
  let inputs:=WordHashCommonBackendCPUCoreList.run dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported restored
  let planted:=WordHashCommonBackendCPUCoreCallback.run dataWidth (.kernel .insert) inputs
  let firstView:=WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.caller .restore) state.val logical
  let secondView:=WordHashCommonBackendCPUCoreList.after dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported firstView
  let thirdView:=WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.kernel .insert) inputs.val secondView
  have returned:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.caller .restore) state logical reference represented original cache
  rw [WordHashCommonBackendCPUCoreCallback.caller_result] at returned
  have loaded:=WordHashCommonBackendCPUCoreList.correct_cost dataWidth base WordHashInteriorKernelCost.putInputsCode insert_supported
    restored firstView _ returned.1 returned.2.1 returned.2.2.1
  have grown:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.kernel .insert) inputs secondView _ loaded.1 loaded.2.1 loaded.2.2.1
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at grown
  have flagged:=WordHashCommonBackendCPUCoreCallback.correct_cost dataWidth (.kernel .flag) planted thirdView _ grown.1 grown.2.1 grown.2.2.1
  rw [WordHashCommonBackendCPUCoreCallback.kernel_result dataWidth base] at flagged
  exact ⟨WordHashCommonBackendCPUCallbackContinuation.logicalAfter dataWidth (.kernel .flag) planted.val thirdView,
    flagged.1,flagged.2.1,flagged.2.2.1,Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add returned.2.2.2 loaded.2.2.2) grown.2.2.2) flagged.2.2.2⟩

theorem overwrite_stored (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth) (hword : 7<2^dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (overwrite dataWidth base state hword).val.core.memory
      (WordHashPhysicalKernels.overwrite base.val reference) := by
  obtain ⟨view,bank,core,_,_⟩:=overwrite_correct_cost dataWidth base state hword logical reference represented original cache
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ view bank _ core

theorem insert_stored (dataWidth : Nat) (base : Word dataWidth) (state : Live dataWidth)
    (logical : WordHashCommonBackendOwnedCaller.State dataWidth) (reference : WordHashPhysicalStack.State dataWidth)
    (represented : Rep dataWidth state.val.core.memory logical)
    (original : WordHashCommonBackendCore.CoreRep dataWidth (backend dataWidth logical) reference)
    (cache : Cache dataWidth (backend dataWidth logical)) :
    WordHashCommonBackendCPUStoredCore.CoreRep dataWidth (insert dataWidth base state).val.core.memory (inserted base reference) := by
  obtain ⟨view,bank,core,_,_⟩:=insert_correct_cost dataWidth base state logical reference represented original cache
  exact WordHashCommonBackendCPUStoredCore.transport dataWidth _ view bank _ core

end DynamicLexBFS.WordHashCommonBackendCPUBankMutation
