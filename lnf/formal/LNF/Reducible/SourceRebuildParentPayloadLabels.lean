module

import LNF.Reducible.SourceCallerRebuildDecodedChildren
public import LNF.Reducible.SourceRebuildPrepareTreeRows

public section

/-! Parent value labels follow actual constructor and descent writes. The
    virtual row may contain Python None; integer parents must decode by label. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def SourceRebuildParentPayloadLabelDomain {N : Type u} (heap : Heap) (tree : Nat) (label : N → Int) : Prop :=
  ∃ view : ParentDictionaryView heap (.reference tree),
    ∀ key value, view.entries key = some value → value = .none ∨ ∃ node, value = .integer (label node)

theorem parentDictionaryView_entries_unique {heap : Heap} {tree : Value}
    (first second : ParentDictionaryView heap tree) : first.entries = second.entries := by
  have same : first.address = second.address := Value.reference.inj (Option.some.inj (first.fieldRead.symm.trans second.fieldRead))
  have object : Object.dictionary first.entries first.order = .dictionary second.entries second.order := by
    exact Option.some.inj (first.dictionary.symm.trans (by simpa only [same] using second.dictionary))
  exact (Object.dictionary.inj object).1

theorem sourceRebuildParentPayloadLabelDomain_decoded {N : Type u} {heap : Heap} {tree : Nat}
    {label : N → Int} {parents : Nat} {key parent : Int}
    (domain : SourceRebuildParentPayloadLabelDomain heap tree label)
    (field : readAttribute heap (.reference tree) "pred" = some (.reference parents))
    (read : readSubscript heap (.reference parents) (.integer key) = some (.integer parent)) :
    ∃ node, parent = label node := by
  obtain ⟨view,range⟩ := domain
  have same : parents = view.address := Value.reference.inj (Option.some.inj (field.symm.trans view.fieldRead))
  have entry : view.entries key = some (.integer parent) := by
    simpa only [same,parentDictionary_lookup] using read
  rcases range key (.integer parent) entry with impossible | ⟨node,encoded⟩
  · cases impossible
  · exact ⟨node,Value.integer.inj encoded⟩

theorem sourceTreeConstructor_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} (label : N → Int)
    (run : SourceTreeConstructorRun layout root check depth before after) :
    SourceRebuildParentPayloadLabelDomain after.heap layout.tree label := by
  obtain ⟨order,attributes⟩ := sourceTreeConstructor_attributes run
  let view : ParentDictionaryView after.heap (.reference layout.tree) :=
    ⟨layout.parents,_,[root],(sourceTreeConstructor_payloads run).2.2.1,
      by cases depth <;> simp [readAttribute,attributes,constructorAttributes,attributePut]⟩
  refine ⟨view,?_⟩
  intro key value entry
  by_cases same : key = root
  · exact Or.inl (by simpa [view,same] using entry.symm)
  · simp [view,same] at entry

theorem sourceRebuildParentPayloadLabelDomain_allocate {N : Type u} {before after : OwnedHeap}
    {tree address : Nat} {label : N → Int} {role : StorageRole} {object : Object}
    (attributes : ∃ fields order, before.heap tree = some (.attributes fields order))
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (run : allocateOwned before address role object = some after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  obtain ⟨view,range⟩ := domain
  obtain ⟨fields,order,typed⟩ := attributes
  have frame := allocateOwned_existingObjects run tree (.attributes fields order) typed
  exact ⟨⟨view.address,view.entries,view.order,(allocateOwned_existingObjects run _ _ view.dictionary).trans view.dictionary,
    by simpa only [readAttribute,frame] using view.fieldRead⟩,range⟩

theorem sourceBackendSeed_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (label : N → Int) (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceRebuildParentPayloadLabelDomain after.heap layout.tree label := by
  cases run with
  | seed tree clock =>
    have domain := sourceTreeConstructor_parentPayloadLabelDomain label tree
    obtain ⟨order,attributes⟩ := sourceTreeConstructor_attributes tree
    cases clock with
    | dictionaries interval rev =>
      have intervalAttributes := (allocateOwned_existingObjects interval _ _ attributes).trans attributes
      exact sourceRebuildParentPayloadLabelDomain_allocate ⟨_,order,intervalAttributes⟩
        (sourceRebuildParentPayloadLabelDomain_allocate ⟨_,order,attributes⟩ domain interval) rev

theorem sourceTreeAddNode_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph cell : Nat} {node : Int} {label : N → Int} {root : N}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer (label root)))
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  obtain ⟨view,range⟩ := domain
  obtain ⟨next⟩ := sourceTreeAddNode_parentDictionaryView run
  obtain ⟨rootAfter,entries,order,typed,written⟩ := sourceTreeAddNode_parentWrites rootRead view.fieldRead run
  obtain ⟨fields,keys,attributes⟩ := storage.core.fields.attributes
  have frame := maintainedHistory_attributeFrame attributes (sourceTreeAddNode_history storage run)
  let actual : ParentDictionaryView after.heap (.reference tree) :=
    ⟨view.address,entries,order,typed,by simpa only [readAttribute,frame] using view.fieldRead⟩
  refine ⟨next,?_⟩
  intro candidate value entry
  by_cases same : candidate = node
  · have newEntry : next.entries node = some (.integer (label root)) := by
      rw [parentDictionaryView_entries_unique next actual]
      exact written
    have encoded : value = .integer (label root) := Option.some.inj (entry.symm.trans (by simpa only [same] using newEntry))
    exact Or.inr ⟨root,encoded⟩
  · obtain ⟨oldNext,address,oldEntry⟩ := sourceTreeAddNode_oldParentRow storage view same run
    have prior : view.entries candidate = some value := by
      rw [← oldEntry,← parentDictionaryView_entries_unique next oldNext]
      exact entry
    exact range candidate value prior

theorem sourceTreeAddEdge_parentPayloadLabelDomain {N : Type u} {heap after : Heap} {tree : Nat}
    {label : N → Int} {parent : N} {child root : Int}
    (domain : SourceRebuildParentPayloadLabelDomain heap tree label)
    (run : SourceDefaultTreeAddEdgeRun heap tree (label parent) child root after) :
    SourceRebuildParentPayloadLabelDomain after tree label := by
  obtain ⟨view,range⟩ := domain
  have core : TreeAddCoreRun heap (.reference tree) (label parent) child root after := by
    cases run with
    | virtualReturn header virtual rootRead append => exact .virtualAppend header virtual rootRead append
    | realReturn different body depthFalse checkFalse => exact body
  obtain ⟨next,address,contents⟩ := treeAddCore_parent (label parent) child root view core
  refine ⟨next,?_⟩
  intro candidate value entry
  rw [contents candidate] at entry
  by_cases same : candidate = child
  · exact Or.inr ⟨parent,by simpa [same] using entry.symm⟩
  · exact range candidate value (by simpa [same] using entry)

theorem sourceRebuildTuplePush_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {node : Int} {pre : Value} {label : N → Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (run : SourceRebuildTuplePushRun stack node pre before after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  obtain ⟨view,range⟩ := domain
  obtain ⟨fields,order,attributes⟩ := storage.core.fields.attributes
  have history := sourceRebuildTuplePush_history (tree := tree) (children := children)
    (intervals := intervals) (reverse := reverse) (graph := graph) run
  have frame := maintainedHistory_attributeFrame attributes history
  exact ⟨⟨view.address,view.entries,view.order,sourceRebuildTuplePush_dictionaryFrame view.dictionary run,
    by simpa only [readAttribute,frame] using view.fieldRead⟩,range⟩

theorem sourceRebuildDescend_parentPayloadLabelDomain {N : Type u} {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {label : N → Int} {root parent : N}
    {child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : SourceRebuildParentPayloadLabelDomain before.heap tree label)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer (label root)))
    (run : SourceRebuildDescendRun tree children stack (label parent) child pre before after) :
    SourceRebuildParentPayloadLabelDomain after.heap tree label := by
  cases run with
  | descend treeNode treeEdge parentPush childPush =>
    have nodeDomain := sourceTreeAddNode_parentPayloadLabelDomain storage domain rootRead treeNode
    have nodeStorage := sourceTreeAddNode_maintained storage treeNode
    have edgeDomain := sourceTreeAddEdge_parentPayloadLabelDomain nodeDomain treeEdge
    have edgeStorage := sourceTreeAddEdge_maintained nodeStorage treeEdge
    have pushed := sourceRebuildTuplePush_parentPayloadLabelDomain edgeStorage edgeDomain parentPush
    have history := sourceRebuildTuplePush_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) parentPush
    exact sourceRebuildTuplePush_parentPayloadLabelDomain (maintainedHistory_projection edgeStorage history) pushed childPush

end LNF.Reducible.DfsD3
