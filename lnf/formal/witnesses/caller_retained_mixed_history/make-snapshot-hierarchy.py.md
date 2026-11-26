import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
p='''import LNF.Reducible.SourceCallerRejectedOuterReads
import LNF.Reducible.SourceCallerNonTreeDeletionSnapshot

/-! Ordinary semantic child/parent contents are extracted from BEFORE native
memory and reconstructed at current snapshot row addresses using registries. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

structure SnapshotHierarchyValues {N : Type u} (data : DfsSnapshotPayload)
    (label : N → Int) (tree : HybridTree N) : Prop where
  children : ∀ node, data.children (label node) = some (encodeNodes label (tree.children node))
  parents : ∀ node, data.parents (label node) = some (sourceNodeValue label (tree.parent node))

theorem dfsSnapshotReads_hierarchyValues {N : Type u} {state : OwnedHeap}
    {layout : ChildLayout N} {parent intervals reverse : Nat} {data : DfsSnapshotPayload}
    {tree : HybridTree N}
    (reads : DfsSnapshotReads state.heap layout.tree layout.dictionary intervals reverse data)
    (memory : HierarchyMemory state layout parent tree) :
    SnapshotHierarchyValues data layout.label tree := by
  constructor
  · intro node
    have entry : snapshotStoredEntries state.heap layout.dictionary (layout.label node) =
        some (.reference (layout.cell node)) := by
      simpa only [readSubscript,reads.childrenData.typed] using memory.children.cellRead node
    obtain ⟨cell,values,reference,typed,value⟩ := reads.childrenData.cells _ _ entry
    have same := Value.reference.inj reference
    rw [← same] at typed
    have equal := Object.array.inj (Option.some.inj (typed.symm.trans (memory.children.arrays node)))
    simpa only [equal] using value
  · intro node
    obtain ⟨address,field,typed⟩ := reads.parentsData
    have same := Value.reference.inj (Option.some.inj (memory.parentField.symm.trans field))
    subst address
    simpa only [readSubscript,typed] using memory.parentReads node

theorem dfsSnapshotReads_hierarchyMemory {N : Type u} {state : OwnedHeap}
    {caller : SourceRedSeqStateLayout} {label : N → Int} {data : DfsSnapshotPayload}
    {tree : HybridTree N}
    (memory : SourceJointCallerMemory state caller)
    (injective : Function.Injective label)
    (field : readAttribute state.heap (.reference caller.dfs.tree) "succ" = some (.reference caller.dfs.successors))
    (reads : DfsSnapshotReads state.heap caller.dfs.tree caller.dfs.successors caller.intervals caller.reverse data)
    (values : SnapshotHierarchyValues data label tree) :
    ∃ cells : N → Nat, ∃ parent : Nat,
      HierarchyMemory state ⟨label,injective,caller.dfs.tree,caller.dfs.successors,cells⟩ parent tree := by
  classical
  have rows : ∀ node : N, ∃ cell,
      readSubscript state.heap (.reference caller.dfs.successors) (.integer (label node)) = some (.reference cell) ∧
      state.heap cell = some (.array (encodeNodes label (tree.children node))) := by
    intro node
    exact snapshotDictionaryLists_dataRead reads.childrenData (values.children node)
  let cells := fun node => Classical.choose (rows node)
  have references := fun node => (Classical.choose_spec (rows node)).1
  have arrays := fun node => (Classical.choose_spec (rows node)).2
  let layout : ChildLayout N := ⟨label,injective,caller.dfs.tree,caller.dfs.successors,cells⟩
  have children : ChildMemory state.owners state.heap layout (encodedChildren layout tree.children) :=
    childMemory_from_registry memory.storage.core.children field references arrays memory.storage.core.fields.owned
  obtain ⟨parent,parentField,parentTyped⟩ := reads.parentsData
  obtain ⟨actual,reference,owned⟩ := memory.storage.core.fields.fields "pred" .parentDictionary (by decide) _ parentField
  have same : parent = actual := Value.reference.inj reference
  refine ⟨cells,parent,children,parentField,?_,?_⟩
  · intro node
    simpa only [readSubscript,parentTyped] using values.parents node
  · simpa only [same] using owned

end LNF.Reducible.DfsD3
'''
Path('lnf/formal/LNF/Reducible/SourceSnapshotHierarchyValues.lean').write_text(p)
