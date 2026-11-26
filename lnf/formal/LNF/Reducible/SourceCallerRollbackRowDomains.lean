module

import LNF.Reducible.SourceCallerInsertionSemanticRows
public import LNF.Reducible.SourceCallerDictionaryTypeHistory
import LNF.Reducible.SourceCallerConstructorRowDomains

public section

/-! Exact all-key domains through actual source rollback branches. Snapshot
copies restore values into freshly allocated rows, so row addresses need not
be equal. Cleanup and accepted probes remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem snapshotList_domain {heap : Heap} {dictionary : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap dictionary data order) (key : Int) :
    readSubscript heap (.reference dictionary) (.integer key) ≠ none ↔ data key ≠ none := by
  simpa only [readSubscript,view.typed] using not_congr (view.absent key)

private theorem snapshotList_reference {heap : Heap} {dictionary : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap dictionary data order) {key : Int}
    (present : readSubscript heap (.reference dictionary) (.integer key) ≠ none) :
    ∃ cell values, readSubscript heap (.reference dictionary) (.integer key) = some (.reference cell) ∧
      heap cell = some (.array values) ∧ data key = some values := by
  have keyPresent : snapshotStoredEntries heap dictionary key ≠ none := by
    simpa only [readSubscript,view.typed] using present
  cases entry : snapshotStoredEntries heap dictionary key with
  | none => exact False.elim (keyPresent entry)
  | some value =>
    obtain ⟨cell,values,same,typed,content⟩ := view.cells key value entry
    exact ⟨cell,values,by simp only [readSubscript,view.typed,entry,same],typed,content⟩

private theorem snapshot_sameDomains {before after : Heap} {tree children intervals reverse : Nat}
    {data : DfsSnapshotPayload}
    (old : DfsSnapshotReads before tree children intervals reverse data)
    (current : DfsSnapshotReads after tree children intervals reverse data) :
    ∀ key : Int,
      (readSubscript after (.reference children) (.integer key) ≠ none ↔
        readSubscript before (.reference children) (.integer key) ≠ none) ∧
      (readSubscript after (.reference intervals) (.integer key) ≠ none ↔
        readSubscript before (.reference intervals) (.integer key) ≠ none) := by
  intro key
  exact ⟨(snapshotList_domain current.childrenData key).trans (snapshotList_domain old.childrenData key).symm,
    (snapshotList_domain current.intervalData key).trans (snapshotList_domain old.intervalData key).symm⟩

theorem sourceRedSeqInsertionRollbackRun_rowDomains {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none) := by
  have current := (sourceRedSeqInsertionRollbackRun_result memory run).2.1
  cases run with
  | rollback reads probe restore crosscheck withdraw => exact snapshot_sameDomains reads current

theorem sourceRedSeqInsertionRollbackRun_rowReferences {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {source target : Int} {data : DfsSnapshotPayload}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqInsertionRollbackRun layout capture source target data before after) :
    ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none →
        ∃ cell values, readSubscript after.heap (.reference layout.dfs.successors) (.integer key) = some (.reference cell) ∧
          after.heap cell = some (.array values) ∧ data.children key = some values) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none →
        ∃ cell values, readSubscript after.heap (.reference layout.intervals) (.integer key) = some (.reference cell) ∧
          after.heap cell = some (.array values) ∧ data.intervals key = some values) := by
  have current := (sourceRedSeqInsertionRollbackRun_result memory run).2.1
  have domains := sourceRedSeqInsertionRollbackRun_rowDomains memory run
  intro key
  exact ⟨fun present => snapshotList_reference current.childrenData ((domains key).1.mpr present),
    fun present => snapshotList_reference current.intervalData ((domains key).2.mpr present)⟩

theorem sourceRedSeqDeletionRun_caught_rowDomains {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqDeletionRun layout capture root source target before after outcome)
    (caught : outcome ≠ .returned true) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none) := by
  cases run with
  | accepted childField reads remove binder cleanup => exact False.elim (caught rfl)
  | caught reads remove binder reinsert crosscheck =>
    have current := (sourceRedSeqDeletionRun_rejectionData memory reads remove binder reinsert crosscheck).1
    exact snapshot_sameDomains reads current

theorem sourceRedSeqDeletionRun_caught_rowReferences {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {capture : SourceLnfClosureCapture}
    {root source target : Int} {outcome : SourceRedSeqDeletionOutcome}
    (memory : SourceJointCallerMemory before layout)
    (run : SourceRedSeqDeletionRun layout capture root source target before after outcome)
    (caught : outcome ≠ .returned true) :
    ∀ key : Int,
      (readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none →
        ∃ cell values, readSubscript after.heap (.reference layout.dfs.successors) (.integer key) = some (.reference cell) ∧ after.heap cell = some (.array values)) ∧
      (readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none →
        ∃ cell values, readSubscript after.heap (.reference layout.intervals) (.integer key) = some (.reference cell) ∧ after.heap cell = some (.array values)) := by
  have domains := sourceRedSeqDeletionRun_caught_rowDomains memory run caught
  cases run with
  | accepted childField reads remove binder cleanup => exact False.elim (caught rfl)
  | caught reads remove binder reinsert crosscheck =>
    have current := (sourceRedSeqDeletionRun_rejectionData memory reads remove binder reinsert crosscheck).1
    intro key
    constructor
    · intro present
      obtain ⟨cell,values,reference,typed,content⟩ := snapshotList_reference current.childrenData ((domains key).1.mpr present)
      exact ⟨cell,values,reference,typed⟩
    · intro present
      obtain ⟨cell,values,reference,typed,content⟩ := snapshotList_reference current.intervalData ((domains key).2.mpr present)
      exact ⟨cell,values,reference,typed⟩

inductive SourceCaughtDeletionCalls (layout : SourceRedSeqStateLayout) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceCaughtDeletionCalls layout state state
  | step {before middle after : OwnedHeap} {capture : SourceLnfClosureCapture}
      {source target : Int} {outcome : SourceRedSeqDeletionOutcome}
      (head : SourceRedSeqDeletionRun layout capture 1 source target before middle outcome)
      (caught : outcome ≠ .returned true)
      (tail : SourceCaughtDeletionCalls layout middle after) : SourceCaughtDeletionCalls layout before after

private theorem caughtCalls_complete {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (calls : SourceCaughtDeletionCalls layout before after) : SourceRedSeqCompleteCallsHistory layout before after := by
  induction calls with
  | done state => exact .done state
  | step head caught tail ih => exact .deletion head ih

private theorem caughtCalls_domains {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout)
    (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (calls : SourceCaughtDeletionCalls layout before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.dfs.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        readSubscript before.heap (.reference layout.intervals) (.integer key) ≠ none) ∧
      readSubscript after.heap (.reference layout.successors) (.integer key) =
        readSubscript before.heap (.reference layout.successors) (.integer key) := by
  induction calls with
  | done state => intro key; exact ⟨Iff.rfl,Iff.rfl,rfl⟩
  | @step before middle after capture source target outcome head caught tail ih =>
    have first := sourceRedSeqDeletionRun_caught_rowDomains memory head caught
    have graphFrame : middle.heap layout.successors = before.heap layout.successors := by
      cases head with
      | accepted childField reads remove binder cleanup => exact False.elim (caught rfl)
      | caught reads remove binder reinsert crosscheck =>
        exact (sourceRedSeqDeletionRun_rejectionData memory reads remove binder reinsert crosscheck).2.2.1
    have current := sourceRedSeqDeletionRun_result memory different domain head
    have rest := ih current.1 current.2
    intro key
    exact ⟨(rest key).1.trans (first key).1,(rest key).2.1.trans (first key).2,
      (rest key).2.2.trans (by simp only [readSubscript,graphFrame])⟩

theorem sourceRedSeqStateRun_caughtDeletionCalls_keyCoverage {origin initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceCaughtDeletionCalls layout initialized after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.dfs.successors) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) ∧
      (readSubscript after.heap (.reference layout.intervals) (.integer key) ≠ none ↔
        key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none) := by
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceRedSeqStateRun_graphDomain live init
  have frames := caughtCalls_domains memory different domain calls
  have initial := sourceRedSeqStateRun_keyCoverage live init
  intro key
  rw [(frames key).2.2]
  exact ⟨(frames key).1.trans (initial key).1,(frames key).2.1.trans (initial key).2.1⟩

theorem sourceRedSeqStateRun_caughtDeletionCalls_outerReads {origin initialized after : OwnedHeap}
    {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceCaughtDeletionCalls layout initialized after) :
    readAttribute after.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors) ∧
    readAttribute after.heap (.reference layout.dfs.tree) "pred" = some (.reference layout.dfs.parents) ∧
    (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
    (∀ key : Int, key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none →
      ∃ cell, readSubscript after.heap (.reference layout.dfs.successors) (.integer key) = some (.reference cell)) ∧
    (∀ key : Int, key = 0 ∨ readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none →
      ∃ cell, readSubscript after.heap (.reference layout.intervals) (.integer key) = some (.reference cell)) := by
  have complete := caughtCalls_complete calls
  have fields := sourceRedSeqStateRun_completeCalls_defaultFields live init complete
  have parent := (sourceRedSeqStateRun_completeCalls_dictionaryTypes live init complete).1
  have memory := (sourceRedSeqStateRun_completeCalls_graphDomain live init complete).1
  have domains := sourceRedSeqStateRun_caughtDeletionCalls_keyCoverage live init calls
  refine ⟨fields.2.1,fields.2.2.1,parent,?_,?_⟩
  · intro key member
    have present := (domains key).1.mpr member
    cases entry : readSubscript after.heap (.reference layout.dfs.successors) (.integer key) with
    | none => exact False.elim (present entry)
    | some value =>
      obtain ⟨cell,values,same,owned,typed⟩ := memory.storage.core.children.cells key value entry
      exact ⟨cell,congrArg some same⟩
  · intro key member
    have present := (domains key).2.mpr member
    cases entry : readSubscript after.heap (.reference layout.intervals) (.integer key) with
    | none => exact False.elim (present entry)
    | some value =>
      obtain ⟨clock⟩ := memory.storage.core.clock
      obtain ⟨cell,same,owned⟩ := clock.cellsOwned key value entry
      exact ⟨cell,congrArg some same⟩
end LNF.Reducible.DfsD3
