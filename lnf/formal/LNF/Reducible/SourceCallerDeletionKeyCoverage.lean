module

import LNF.Reducible.SourceCallerInsertionKeyCoverage
import LNF.Reducible.SourceDfsNonTreeRowReads
public import LNF.Reducible.SourceRedSeqDeletionCaller

public section

/-! Actual normal deletion binder preserves native row coverage when its
literal parent guard is non-tree. No AFTER row/domain/frame is supplied.
Cleanup and tree-edge deletion are separate source obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem coverage_transport {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (children : after.heap layout.dfs.successors = before.heap layout.dfs.successors)
    (intervals : after.heap layout.intervals = before.heap layout.intervals)
    (successors : after.heap layout.successors = before.heap layout.successors)
    (predecessors : after.heap layout.predecessors = before.heap layout.predecessors)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none)) : ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  intro key
  simpa only [readSubscript,children,intervals,successors,predecessors] using coverage key


theorem sourceCallerDeletionPrepareRun_existingFrame {before after : OwnedHeap}
    {tree children intervals reverse : Nat} {source target : Int}
    {kind : Value} {moved : Option Nat} {snapshot : Option DfsRestoreInputs}
    (run : SourceCallerDeletionPrepareRun tree children intervals reverse source target before kind moved snapshot after) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | skipped => exact fun _ _ _ => rfl
  | captured classify subtree save =>
    exact existingObjects_trans (sourceCallerSubtree_existingFrame subtree) (sourceDfsSnapshot_existingFrame save)

theorem sourceRedSeqDeletionBinderRun_nonTree_keyCoverage {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture} {source target parent : Int}
    {dictionary : Value} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (reads : DfsSnapshotReads before.heap layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse data)
    (parentField : readAttribute before.heap (.reference layout.dfs.tree) "pred" = some dictionary)
    (parentRead : readSubscript before.heap dictionary (.integer target) = some (.integer parent))
    (nonTree : parent ≠ source)
    (coverage : ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript before.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.predecessors) (.integer key) ≠ none))
    (run : SourceRedSeqDeletionBinderRun layout capture source target before after .returnedNone) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔
        readSubscript after.heap (.reference layout.predecessors) (.integer key) ≠ none) := by
  cases run with
  | @returned kind moved snapshot prepared probed after prepare dfsOperands probe lnfOperands callback =>
    have first := sourceCallerDeletionPrepareRun_memory memory prepare
    have objectFrame := sourceCallerDeletionPrepareRun_existingFrame prepare
    obtain ⟨treeEntries,treeOrder,treeTyped⟩ := memory.storage.core.fields.attributes
    have field : readAttribute _ (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) :=
      (existingObjects_attribute objectFrame treeTyped "succ").trans childField
    have parentField' := (existingObjects_attribute objectFrame treeTyped "pred").trans parentField
    obtain ⟨parentAddress,parentReadField,parentHeap⟩ := reads.parentsData
    have parentReference : dictionary = .reference parentAddress := by
      simpa only [parentField,Option.some.injEq] using parentReadField
    have parentRead' : readSubscript prepared.heap dictionary (.integer target) = some (.integer parent) := by
      rw [parentReference] at parentRead ⊢
      exact (existingObjects_subscript objectFrame parentHeap (.integer target)).trans parentRead
    have rows := sourceDeletionWhole_nonTree_rowReads (callerGraphStorage_successors first.1.storage) probe parentField' parentRead' nonTree
    have second := sourceJointCallerMemory_deletionDfs first.1 field probe
    have last := (sourceLnfDeletionCallbackRun_result second.1.storage second.1.lnf callback).2.2
    obtain ⟨address,entries,order,reference,childTyped,childOwner⟩ := memory.storage.core.children.dictionary
    have childSame := Value.reference.inj reference
    subst address
    obtain ⟨clock⟩ := memory.storage.core.clock
    have intervalTyped : before.heap layout.intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by
      simpa only [Value.reference.inj clock.intervalReference] using clock.intervalHeap
    have childFirst := objectFrame _ _ childTyped
    have intervalFirst := objectFrame _ _ intervalTyped
    have childLast := (last _ _ (childRegistry_dictionaryOwned second.1.storage.core.children) trivial).1
    obtain ⟨lastClock⟩ := second.1.storage.core.clock
    have intervalOwner : _ := lastClock.intervalOwned
    have intervalLast := (last _ _ intervalOwner trivial).1
    have graph := (sourceRedSeqDeletionBinderRun_result memory childField reads (.returned prepare dfsOperands probe lnfOperands callback)).2.1
    have succFrame := (graph _ _ memory.storage.successors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    have predFrame := (graph _ _ memory.storage.predecessors.owned (by simp [GraphPayloadRegion,graphDictionaryRole])).1
    intro key
    have childRead : readSubscript after.heap (.reference layout.dfs.successors) (.integer key) = readSubscript before.heap (.reference layout.dfs.successors) (.integer key) := by
      simpa only [readSubscript,childLast,childFirst] using (rows key).1
    have intervalRead : readSubscript after.heap (.reference layout.intervals) (.integer key) = readSubscript before.heap (.reference layout.intervals) (.integer key) := by
      have intervalSame := Value.reference.inj lastClock.intervalReference
      have framed : after.heap layout.intervals = probed.heap layout.intervals := by simpa only [← intervalSame] using intervalLast
      simpa only [readSubscript,framed,intervalFirst] using (rows key).2
    rw [childRead,intervalRead]
    simpa only [readSubscript,succFrame,predFrame] using coverage key
end LNF.Reducible.DfsD3
