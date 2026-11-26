from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
forest=(f/'SourceUfFallbackForestReceiver.lean').read_text()
s='''import LNF.Reducible.SourceUfFallbackHelperReferences
import LNF.Reducible.SourceUfFallbackPairedGraphRollback
import LNF.Reducible.SourceUfRestoreGraphFrames

/-! Actual full fallback restore helper frames native graph dictionaries and
sets. Every receiver and ownership exclusion is derived from original storage
and actual caller/fallback history; no desired AFTER frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+forest[forest.index('private theorem assign_set'):forest.index('theorem sourceUfFallbackReject_restoreDfs_forestReceiver')]
ref=(f/'SourceUfFallbackHelperReferences.lean').read_text();header=ref[ref.index('theorem sourceUfFallbackReject_restoreHelper_dfsReferences'):ref.index('    readAttribute final.heap',ref.index('theorem sourceUfFallbackReject_restoreHelper_dfsReferences'))]
header=header.replace('sourceUfFallbackReject_restoreHelper_dfsReferences','sourceUfFallbackReject_restoreHelper_graphFrame')
s+=header+'''    (∀ address entries order, cleaned.heap address = some (.dictionary entries order) →
      cleaned.owners address = some (.privateStorage 5) → final.heap address = cleaned.heap address) ∧
    (∀ address values, cleaned.heap address = some (.set values) → final.heap address = cleaned.heap address) ∧
    final.owners = cleaned.owners := by
  have caller := caller_context storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs
  have history := sourceUfInsertionCapture_history storage capture
  have oldOwners := maintainedHistory_oldOwners storage history
  have enteredCaller : entered.owners self = some (.privateStorage token) := by
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using caller.2.2.1
  have enteredLive := ownedTreeAttributeAssign_live caller.2.1.core.live fallbackWrite
  have enteredGraph := assign_graph caller.2.1.successors fallbackWrite
  have enteredOwners : ∀ address role, probed.owners address = some role → entered.owners address = some role := by
    intro address role owned
    simpa only [ownedTreeAttributeAssign_owners fallbackWrite] using owned
  have failureOwners := sourceUfFallbackFailure_oldOwners enteredLive enteredGraph enteredCaller fallback
  have cleanupFrames := sourceUfRejectGraphCleanup_frames cleanup
  have probedOwners : ∀ address role, probed.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    rw [cleanupFrames.1]
    exact failureOwners _ _ (enteredOwners _ _ owned)
  have currentOwners : ∀ address role, before.owners address = some role → cleaned.owners address = some role := by
    intro address role owned
    exact probedOwners _ _ (caller.2.2.2 _ _ (oldOwners _ _ owned))
  obtain ⟨treeAttrs,treeOrder,probedTreeTyped⟩ := caller.2.1.core.fields.attributes
  have treeDifferent : targets.tree ≠ self := by
    intro same
    have treeOwned := caller.2.1.core.fields.owned
    rw [same,caller.2.2.1] at treeOwned
    cases treeOwned
  have counterTree := ufAttributeAssign_other treeDifferent fallbackWrite
  have enteredTree : entered.heap targets.tree = some (.attributes treeAttrs treeOrder) := counterTree.trans probedTreeTyped
  have fallbackTree := sourceUfFallbackFailure_oldTreeAttributeFrame enteredLive enteredGraph enteredTree
    (enteredOwners _ _ caller.2.1.core.fields.owned) enteredCaller fallback
  have cleanupTree := cleanupFrames.2 _ _ (fallbackTree.1.trans enteredTree) (by trivial)
  have cleanTree := cleanupTree.trans (fallbackTree.1.trans counterTree)
  have cleanRegistry : TreeFieldRegistry cleaned targets.tree := by
    refine ⟨probedOwners _ _ caller.2.1.core.fields.owned,⟨treeAttrs,treeOrder,cleanTree.trans probedTreeTyped⟩,?_⟩
    intro name role declared receiver read
    have oldRead : readAttribute probed.heap (.reference targets.tree) name = some receiver := by
      simpa only [readAttribute,cleanTree] using read
    obtain ⟨address,reference,owned⟩ := caller.2.1.core.fields.fields name role declared receiver oldRead
    exact ⟨address,reference,probedOwners _ _ owned⟩
  have treeFrame := sourceUfCaller_registrationDfs_treeAttributeFrame storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have originalChild : readAttribute before.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    cases capture with
    | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
      cases dfs with
      | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact childField
  have childRead : readAttribute cleaned.heap (.reference targets.tree) "succ" = some (.reference targets.children) := by
    simpa only [readAttribute,cleanTree,treeFrame] using originalChild
  have callerForest := sourceUfCaller_registrationDfs_forestReceiver storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different lpOwned forestOwned reads items capture registration edge dfs
  have counterLp := ufAttributeAssign_other different fallbackWrite
  have enteredForest : readAttribute entered.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,counterLp] using callerForest
  obtain ⟨lpEntries,lpOrder,enteredLpTyped⟩ := ufReadAttribute_beforeType enteredForest
  have fallbackLp := sourceUfFallbackFailure_existingAttributeFrame enteredLive enteredGraph enteredLpTyped
    (enteredOwners _ _ (caller.2.2.2 _ _ (oldOwners _ _ lpOwned))) different enteredCaller fallback
  have cleanupLp := cleanupFrames.2 _ _ (fallbackLp.1.trans enteredLpTyped) (by trivial)
  have forestRead : readAttribute cleaned.heap (.reference targets.lp) "djs_forest" = some (.reference targets.forest) := by
    simpa only [readAttribute,cleanupLp,fallbackLp.1] using enteredForest
  have targetOwners : ∀ target, target ∈ [targets.children,targets.intervals,targets.reverse,targets.parents,targets.types] → cleaned.owners target ≠ some (.privateStorage 5) := by
    have childOwner := currentOwners _ _ (childRegistry_dictionaryOwned storage.core.children)
    obtain ⟨clock⟩ := storage.core.clock
    have intSame := Value.reference.inj clock.intervalReference
    have revSame := Value.reference.inj clock.reverseReference
    have intOwner := currentOwners _ _ clock.intervalOwned
    have revOwner := currentOwners _ _ clock.reverseOwned
    have parOwner := currentOwners _ _ parentOwned
    have typeOwner := currentOwners _ _ typeOwned
    intro target member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · simp [childOwner]
    · simpa only [intSame,intOwner] using (by decide : (some StorageRole.intervalDictionary : Option StorageRole) ≠ some (.privateStorage 5))
    · simpa only [revSame,revOwner] using (by decide : (some StorageRole.reverseDictionary : Option StorageRole) ≠ some (.privateStorage 5))
    · rw [parOwner]; cases parentAllowed <;> simp_all
    · rw [typeOwner]; cases typeAllowed <;> simp_all
  have inputs := sourceUfCaller_registrationDfsFallbackReject_savedInputs storage predRegistry parentOwned typeOwned selfOwned parentAllowed typeAllowed parentExcluded typeExcluded selfExcluded notGraph notSet lpTyped different forestOwned reads items capture registration edge dfs _fallbackRead fallbackWrite _costRead fallback cleanup
  exact ⟨fun address entries order typed owned => sourceUfInsertionRestore_graphDictionaryFrame typed owned
      inputs.2.2.2.2.1 cleanRegistry childRead forestRead (currentOwners _ _ forestOwned) targetOwners run,
    fun address values typed => sourceUfInsertionRestore_setFrame typed run,
    sourceUfInsertionRestore_owners run⟩

end LNF.Reducible.DfsD3
'''
(f/'SourceUfFallbackHelperGraph.lean').write_text(s)
