module

public import LNF.Reducible.SourceUfRebuildNormal

public section

/-! Actual UF initializer prefix followed by SAME actual normal rebuild.
    Before live/private owner only; no assumed graph or result reads after init. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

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

inductive SourceUfInitNormalRun (layout : TreeConstructorLayout)
    (self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts : Nat)
    (root : Int) (factor : Value) (order : Option Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | execute {initialized after : OwnedHeap}
      (prefixRun : SourceUfInitGraphPrefixRun self graph succCell pred predCell root factor before initialized)
      (rebuild : SourceUfRebuildNormalRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts order initialized after) :
      SourceUfInitNormalRun layout self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts root factor order before after

theorem sourceUfInit_normalStorage {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts token : Nat}
    {root : Int} {factor : Value} {order : Option Nat}
    (live : StorageLive before)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfInitNormalRun layout self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts root factor order before after) :
    CallerGraphStorage after layout.tree layout.successors intervals reverse graph pred ∧
      after.owners self = some (.privateStorage token) := by
  cases run with
  | execute prefixRun rebuild =>
    obtain ⟨initialLive,succMemory,predMemory,succRegistry,predRegistry,rootRead,succRead,predRead,countRead⟩ :=
      sourceUfInitGraphPrefix_rebuildInputs live prefixRun
    exact sourceUfRebuild_normalStorage initialLive succRegistry predRegistry
      (init_oldOwner live owned prefixRun) predRead rebuild

theorem sourceUfInit_normalResultFields {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts token : Nat}
    {root : Int} {factor : Value} {order : Option Nat}
    (live : StorageLive before)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfInitNormalRun layout self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts root factor order before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference layout.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference reverse) ∧
    readAttribute after.heap (.reference self) "lp" = some (.reference lp) ∧
    readAttribute after.heap (.reference self) "loopParent" = some (.reference parents) ∧
    readAttribute after.heap (.reference self) "looptype" = some (.reference types) := by
  cases run with
  | execute prefixRun rebuild =>
    obtain ⟨initialLive,succMemory,predMemory,succRegistry,predRegistry,rootRead,succRead,predRead,countRead⟩ :=
      sourceUfInitGraphPrefix_rebuildInputs live prefixRun
    exact sourceUfRebuild_normalResultFields initialLive succRegistry predRegistry
      (init_oldOwner live owned prefixRun) predRead rebuild

end LNF.Reducible.DfsD3
