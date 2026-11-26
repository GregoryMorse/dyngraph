module

public import LNF.Reducible.SourceSelectorPendingHierarchy
import LNF.Reducible.SourceCallerDeletionMemory

public section

/-! Encoded graph data through actual deletion effects. BEFORE registries come
    from caller construction/restore memory; no AFTER registry is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem graphInputReads_graphPayloadFrame {before after : OwnedHeap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout root successors)
    (frame : GraphPayloadFrame before after) : GraphInputReads after.heap layout root successors := by
  have dictionary := (frame _ _ registry.owned (by simp [GraphPayloadRegion, graphDictionaryRole])).1
  obtain ⟨entries,order,typed⟩ := reads.dictionary
  refine ⟨⟨entries,order,dictionary.trans typed⟩,?_,?_,reads.realChildren⟩
  · intro node real
    simpa only [readSubscript,dictionary] using reads.cellRead node real
  · intro node real
    obtain ⟨address,values,reference,owned,setRead⟩ := registry.cells _ _ (reads.cellRead node real)
    have same : layout.cell node = address := Value.reference.inj reference
    have cell := (frame _ _ owned (by simp [GraphPayloadRegion,graphSuccessorRole])).1
    simpa only [← same] using cell.trans (by simpa only [same] using reads.sets node real)

theorem sourceJointCallerMemory_deletionPredecessorReads {before after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {label : N → Int} {injective : Function.Injective label}
    {cells : N → Nat} {root : N} {predecessors : N → List N} {source target : Int}
    (memory : SourceJointCallerMemory before layout)
    (reads : GraphInputReads before.heap ⟨label,injective,layout.predecessors,cells⟩ root predecessors)
    (childField : readAttribute before.heap (.reference layout.dfs.tree) "succ" = some (.reference layout.dfs.successors))
    (run : SourceDeletionWholeRun layout.dfs.tree layout.dfs.successors layout.intervals layout.reverse
      layout.successors layout.predecessors source target before after) :
    SourceJointCallerMemory after layout ∧
      GraphInputReads after.heap ⟨label,injective,layout.predecessors,cells⟩ root predecessors := by
  have result := sourceJointCallerMemory_deletionDfs memory childField run
  exact ⟨result.1,graphInputReads_graphPayloadFrame memory.storage.predecessors reads result.2.2.1⟩

theorem sourceDfsRestore_predecessorReads {before after : OwnedHeap}
    {tree children intervals reverse graph pred childTemporary intervalTemporary : Nat}
    {label : N → Int} {injective : Function.Injective label} {cells : N → Nat}
    {root : N} {predecessors : N → List N} {snapshot : DfsRestoreInputs}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (reads : GraphInputReads before.heap ⟨label,injective,pred,cells⟩ root predecessors)
    (run : SourceDfsRestoreRun tree children intervals reverse snapshot childTemporary intervalTemporary before after) :
    GraphInputReads after.heap ⟨label,injective,pred,cells⟩ root predecessors :=
  graphInputReads_graphPayloadFrame registry reads (sourceDfsRestore_graphFrame storage run)

end LNF.Reducible.DfsD3
