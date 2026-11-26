module

public import LNF.Reducible.SourceWholeRebuildObserver
import LNF.Reducible.SourceCallerConstructorAttributes

public section

/-! UF initializer root and graph inputs to the first rebuild. Actual native
    prefix actions derive the root read; no desired rebuild endpoint is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem root_read {before after : OwnedHeap}
    {self successors succCell predecessors predCell : Nat} {root : Int} {factor : Value}
    (run : SourceUfInitGraphPrefixRun self successors succCell predecessors predCell root factor before after) :
    readAttribute after.heap (.reference self) "root" = some (.integer root) := by
  cases run with
  | @initializeRun rooted factored successored succBound predecessored predBound rebuildsBound fastBound fallbackBound after rootWrite factorWrite succAllocate succWrite predAllocate predWrite rebuildsWrite fastWrite fallbackWrite rejectedWrite =>
    have first : readAttribute rooted.heap (.reference self) "root" = some (.integer root) := by
      rw [ufAttributeAssign_read rootWrite "root"]; rfl
    have second := (ufAttributeAssign_namedFieldFrame (by decide : "root" ≠ "rebuild_factor") factorWrite).trans first
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType second
    have succFrame := sourceCallerRootGraphRun_attributeFrame typed succAllocate
    have third : readAttribute successored.heap (.reference self) "root" = some (.integer root) := by
      simpa only [readAttribute,succFrame] using second
    have fourth := (ufAttributeAssign_namedFieldFrame (by decide : "root" ≠ "succ") succWrite).trans third
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType fourth
    have predFrame := sourceCallerRootGraphRun_attributeFrame typed predAllocate
    have fifth : readAttribute predecessored.heap (.reference self) "root" = some (.integer root) := by
      simpa only [readAttribute,predFrame] using fourth
    exact (ufAttributeAssign_namedFieldFrame (by decide : "root" ≠ "rejected_ops") rejectedWrite).trans
      ((ufAttributeAssign_namedFieldFrame (by decide : "root" ≠ "fallback_ops") fallbackWrite).trans
        ((ufAttributeAssign_namedFieldFrame (by decide : "root" ≠ "fast_path_ops") fastWrite).trans
          ((ufAttributeAssign_namedFieldFrame (by decide : "root" ≠ "rebuilds") rebuildsWrite).trans
            ((ufAttributeAssign_namedFieldFrame (by decide : "root" ≠ "pred") predWrite).trans fifth))))

theorem sourceUfInitGraphPrefix_rebuildInputs {before after : OwnedHeap}
    {self successors succCell predecessors predCell : Nat} {root : Int} {factor : Value}
    (live : StorageLive before)
    (run : SourceUfInitGraphPrefixRun self successors succCell predecessors predCell root factor before after) :
    StorageLive after ∧
    SourceCallerRootGraphMemory after root successors succCell ∧
    SourceCallerRootGraphMemory after root predecessors predCell ∧
    GraphCellRegistry after successors ∧ GraphCellRegistry after predecessors ∧
    readAttribute after.heap (.reference self) "root" = some (.integer root) ∧
    readAttribute after.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute after.heap (.reference self) "pred" = some (.reference predecessors) ∧
    readAttribute after.heap (.reference self) "rejected_ops" = some (.integer 0) := by
  obtain ⟨afterLive,succMemory,predMemory,fields⟩ := sourceUfInitGraphPrefix_graphMemory live run
  exact ⟨afterLive,succMemory,predMemory,sourceCallerRootGraphMemory_registry succMemory,
    sourceCallerRootGraphMemory_registry predMemory,root_read run,fields⟩

private theorem graph_oldOwner {before after : OwnedHeap} {root : Int}
    {dictionary cell address : Nat} {role : StorageRole}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceCallerRootGraphRun root dictionary cell before after) :
    StorageLive after ∧ after.owners address = some role := by
  cases run with
  | construct set dictionary =>
    have nextLive := allocateOwned_live live set
    have nextOwned := (allocateOwned_old_frame live owned set).2.trans owned
    exact ⟨allocateOwned_live nextLive dictionary,
      (allocateOwned_old_frame nextLive nextOwned dictionary).2.trans nextOwned⟩

private theorem init_oldOwner {before after : OwnedHeap}
    {self successors succCell predecessors predCell address : Nat} {role : StorageRole}
    {root : Int} {factor : Value}
    (live : StorageLive before) (owned : before.owners address = some role)
    (run : SourceUfInitGraphPrefixRun self successors succCell predecessors predCell root factor before after) :
    after.owners address = some role := by
  cases run with
  | initializeRun rootWrite factorWrite succAllocate succWrite predAllocate predWrite rebuildsWrite fastWrite fallbackWrite rejectedWrite =>
    have factoredLive := ownedTreeAttributeAssign_live (ownedTreeAttributeAssign_live live rootWrite) factorWrite
    have factoredOwned : _ := owned
    rw [← ownedTreeAttributeAssign_owners rootWrite, ← ownedTreeAttributeAssign_owners factorWrite] at factoredOwned
    obtain ⟨successoredLive,successoredOwned⟩ := graph_oldOwner factoredLive factoredOwned succAllocate
    have boundLive := ownedTreeAttributeAssign_live successoredLive succWrite
    rw [← ownedTreeAttributeAssign_owners succWrite] at successoredOwned
    have predOwned := (graph_oldOwner boundLive successoredOwned predAllocate).2
    simpa only [ownedTreeAttributeAssign_owners rejectedWrite,ownedTreeAttributeAssign_owners fallbackWrite,
      ownedTreeAttributeAssign_owners fastWrite,ownedTreeAttributeAssign_owners rebuildsWrite,
      ownedTreeAttributeAssign_owners predWrite] using predOwned

theorem sourceUfInitGraphPrefix_dfsObserver {before initialized arguments after : OwnedHeap}
    {self successors succCell predecessors predCell sources allsources stack visited intervals reverse token : Nat}
    {root : Int} {factor : Value} {layout : TreeConstructorLayout} {order : Option Nat}
    (live : StorageLive before)
    (initRun : SourceUfInitGraphPrefixRun self successors succCell predecessors predCell root factor before initialized)
    (owned : before.owners self = some (.privateStorage token))
    (rootList : allocateOwned initialized sources (.privateStorage 8) (.array [.integer root]) = some arguments)
    (dfs : SourceWholeRebuildRun layout sources successors allsources stack visited intervals reverse order arguments after) :
    after.heap self = initialized.heap self ∧
    after.owners self = initialized.owners self ∧
    readAttribute after.heap (.reference self) "root" = some (.integer root) ∧
    readAttribute after.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute after.heap (.reference self) "pred" = some (.reference predecessors) := by
  obtain ⟨initialLive,succMemory,predMemory,succRegistry,predRegistry,rootRead,succRead,predRead,countRead⟩ :=
    sourceUfInitGraphPrefix_rebuildInputs live initRun
  obtain ⟨attrs,attributeOrder,typed⟩ := ufReadAttribute_beforeType rootRead
  have initializedOwned := init_oldOwner live owned initRun
  have allocationFrame := allocateOwned_old_frame initialLive initializedOwned rootList
  have argumentOwned := allocationFrame.2.trans initializedOwned
  have argumentTyped := allocationFrame.1.trans typed
  have argumentRegistry := graphRegistry_allocate initialLive succRegistry rootList
  have dfsFrame := sourceWholeRebuild_observerAttributeFrame
    (allocateOwned_live initialLive rootList) argumentRegistry argumentTyped argumentOwned dfs
  have frame := dfsFrame.1.trans allocationFrame.1
  exact ⟨frame,dfsFrame.2.trans allocationFrame.2,
    by simpa only [readAttribute,frame] using rootRead,
    by simpa only [readAttribute,frame] using succRead,
    by simpa only [readAttribute,frame] using predRead⟩

end LNF.Reducible.DfsD3
