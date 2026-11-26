module

public import LNF.Reducible.SourceCallerCompleteAttributeFrames

public section

/-! Constructor plus COMPLETE calls derive the exact current default Tree
    attribute object, including all pointer references/flags/absence. This
    does not infer semantic Jungle/clock/LNF correctness from attributes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRedSeqCompleteCallsHistory_attributeFrame {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (memory : SourceJointCallerMemory before layout) (different : layout.successors ≠ layout.predecessors)
    (domain : SourceCallerGraphDomain before layout)
    (calls : SourceRedSeqCompleteCallsHistory layout before after) : after.heap layout.dfs.tree = before.heap layout.dfs.tree := by
  induction calls with
  | done => rfl
  | insertion head tail ih =>
    have frame := sourceRedSeqInsertionRun_attributeFrame memory head
    exact (ih (sourceRedSeqInsertionRun_memory memory head) (sourceRedSeqInsertionRun_graphDomain memory different domain head)).trans frame
  | deletion head tail ih =>
    have frame := sourceRedSeqDeletionRun_attributeFrame memory head
    have current := sourceRedSeqDeletionRun_result memory different domain head
    exact (ih current.1 current.2).trans frame

theorem sourceRedSeqStateRun_completeCalls_attributes {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized after) :
    ∃ order, after.heap layout.dfs.tree = some (.attributes (constructorAttributes layout.dfs 0 false false) order) := by
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_attributes live init
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  exact ⟨order,(sourceRedSeqCompleteCallsHistory_attributeFrame initial different (sourceRedSeqStateRun_graphDomain live init) calls).trans typed⟩

@[expose] def SourceCallerDefaultFields (heap : Heap) (layout : TreeConstructorLayout) : Prop :=
  readAttribute heap (.reference layout.tree) "virtual_root" = some (.integer 0) ∧
  readAttribute heap (.reference layout.tree) "succ" = some (.reference layout.successors) ∧
  readAttribute heap (.reference layout.tree) "pred" = some (.reference layout.parents) ∧
  readAttribute heap (.reference layout.tree) "root_succ" = some (.reference layout.rootChildren) ∧
  readAttribute heap (.reference layout.tree) "check_validity" = some (.boolean false) ∧
  readAttribute heap (.reference layout.tree) "use_depth" = some (.boolean false) ∧
  readAttribute heap (.reference layout.tree) "level" = none

theorem sourceCallerDefaultFields_ofAttributes {heap : Heap} {layout : TreeConstructorLayout} {order : List String}
    (typed : heap layout.tree = some (.attributes (constructorAttributes layout 0 false false) order)) : SourceCallerDefaultFields heap layout := by
  simp [SourceCallerDefaultFields,readAttribute,typed,constructorAttributes,attributePut]

theorem sourceRedSeqStateRun_completeCalls_defaultFields {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized after) : SourceCallerDefaultFields after.heap layout.dfs := by
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_completeCalls_attributes live init calls
  exact sourceCallerDefaultFields_ofAttributes typed

theorem sourceRedSeqStateRun_completeCalls_allAttributeReads {origin initialized after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive origin) (init : SourceRedSeqStateRun layout 1 origin initialized)
    (calls : SourceRedSeqCompleteCallsHistory layout initialized after) :
    ∀ name, readAttribute after.heap (.reference layout.dfs.tree) name = constructorAttributes layout.dfs 0 false false name := by
  obtain ⟨order,typed⟩ := sourceRedSeqStateRun_completeCalls_attributes live init calls
  intro name
  simp [readAttribute,typed]


theorem sourceCallerDefaultFields_levelTyped {heap : Heap} {layout : TreeConstructorLayout}
    (fields : SourceCallerDefaultFields heap layout) : LevelDictionaryTyped heap (.reference layout.tree) := by
  intro receiver read
  rw [fields.2.2.2.2.2.2] at read
  cases read

end LNF.Reducible.DfsD3
