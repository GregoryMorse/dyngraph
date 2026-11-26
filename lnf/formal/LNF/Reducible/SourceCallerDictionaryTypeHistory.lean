module

public import LNF.Reducible.SourceCallerWholeDictionaryTypes

public section

/-! Constructor plus ONLY complete root1 calls derives current parent/reverse
    types and a concrete parent dictionary view. Nil values are intentional;
    None keys are excluded. No semantic parent/root map is inferred. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqCompleteCallsHistory_dictionaryType {before after : OwnedHeap} {dictionary : Nat} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (calls : SourceRedSeqCompleteCallsHistory layout before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction calls with
  | done => exact typed
  | insertion head tail ih =>
    exact ih (sourceRedSeqInsertionRun_memory memory head) (sourceRedSeqInsertionRun_graphDomain memory different domain head)
      (sourceRedSeqInsertionRun_dictionaryType memory typed head)
  | deletion head tail ih =>
    have current := sourceRedSeqDeletionRun_result memory different domain head
    exact ih current.1 current.2 (sourceRedSeqDeletionRun_dictionaryType memory typed head)

theorem sourceRedSeqStateRun_completeCalls_dictionaryTypes {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized after) :
    (∃ entries order, after.heap layout.dfs.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap layout.reverse = some (.dictionary entries order)) := by
  obtain ⟨parent,rev⟩ := sourceRedSeqStateRun_dictionaryTypes live init
  have memory := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceRedSeqStateRun_graphDomain live init
  exact ⟨sourceRedSeqCompleteCallsHistory_dictionaryType memory different domain parent calls,
    sourceRedSeqCompleteCallsHistory_dictionaryType memory different domain rev calls⟩

theorem sourceRedSeqStateRun_completeCalls_noneKeys {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized after) :
    readSubscript after.heap (.reference layout.dfs.parents) .none = none ∧
    readSubscript after.heap (.reference layout.reverse) .none = none := by
  obtain ⟨parent,rev⟩ := sourceRedSeqStateRun_completeCalls_dictionaryTypes live init calls
  exact ⟨dictionaryType_noneKey parent,dictionaryType_noneKey rev⟩

theorem sourceRedSeqStateRun_completeCalls_parentView {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized after) :
    ∃ view : ParentDictionaryView after.heap (.reference layout.dfs.tree), view.address = layout.dfs.parents := by
  obtain ⟨entries,order,read⟩ := (sourceRedSeqStateRun_completeCalls_dictionaryTypes live init calls).1
  have field := (sourceRedSeqStateRun_completeCalls_defaultFields live init calls).2.2.1
  exact ⟨⟨layout.dfs.parents,entries,order,read,field⟩,rfl⟩

end LNF.Reducible.DfsD3
