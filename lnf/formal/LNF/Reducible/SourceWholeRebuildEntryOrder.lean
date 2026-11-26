module

public import LNF.Reducible.SourceRebuildWhileEntryOrder
import LNF.Reducible.SourceRebuildSeedConstructedKeys

public section

/-! Actual native seed, pending stack, clock bounds and while derive strict
entry ordering for every executed parent edge with entry rows. Caller decoding
and the remaining Jungle clauses are separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceBackendSeed_noIntegerParents {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    ∀ node parent, readSubscript after.heap (.reference layout.parents) (.integer node) ≠ some (.integer parent) := by
  obtain ⟨_,_,parents,_⟩ := sourceBackendSeed_nativeKeyRows run
  intro node parent read
  by_cases same : node = root <;> simp [readSubscript,parents,same] at read

theorem sourceBackendSeed_parentEntryFrontier {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool} {intervals reverse visited : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    SourceRebuildParentVisited after.heap layout.parents visited ∧
    SourceParentEntryOrder after.heap layout.parents intervals := by
  have empty := sourceBackendSeed_noIntegerParents run
  constructor
  · intro child parent read
    exact False.elim (empty child parent read)
  · intro child parent childStart parentStart read childEntry parentEntry
    exact False.elim (empty child parent read)

private theorem allocation_entryAt {before after : OwnedHeap}
    {tree children intervals reverse graph allocated : Nat} {role : StorageRole} {object : Object}
    {candidate start : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : allocateOwned before allocated role object = some after) :
    SourceIntervalEntryAt after.heap intervals candidate start ↔ SourceIntervalEntryAt before.heap intervals candidate start := by
  obtain ⟨clock⟩ := storage.core.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  have typed := clock.intervalHeap
  rw [← same] at typed
  have dictionaryFrame := allocateOwned_existingObjects run _ _ typed
  have cellFrame : ∀ node cell,
      readSubscript before.heap (.reference intervals) (.integer node) = some (.reference cell) →
      after.heap cell = before.heap cell := by
    intro node cell read
    obtain ⟨address,reference,owned⟩ := clock.cellsOwned node _ read
    have equal : cell = address := Value.reference.inj reference
    subst address
    obtain ⟨existing,typed⟩ := storage.core.live _ _ owned
    exact allocateOwned_existingObjects run _ _ typed
  constructor
  · rintro ⟨cell,post,read,array⟩
    have previous : readSubscript before.heap (.reference intervals) (.integer candidate) = some (.reference cell) :=
      by simpa only [readSubscript,dictionaryFrame] using read
    exact ⟨cell,post,previous,by simpa only [cellFrame candidate cell previous] using array⟩
  · rintro ⟨cell,post,read,array⟩
    exact ⟨cell,post,by simpa only [readSubscript,dictionaryFrame] using read,(cellFrame candidate cell read).trans array⟩

theorem sourceWholeRebuild_parentEntryOrder {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceParentEntryOrder after.heap layout.parents intervals := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    obtain ⟨frontier,ordering⟩ := sourceBackendSeed_parentEntryFrontier (visited := visited) seed
    have loopOrdering := sourceRebuildWhile_parentEntryOrder storage header view parentTyped sameKeys
      pending keyRows visitedOwned visitedTyped keys (Or.inr rfl)
      (sourceBackendSeed_intervalPayloadBelow seed) (sourceBackendSeed_intervalVisitedKeys seed) frontier ordering loop
    have current := sourceRebuildWhile_maintained storage loop
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) header.parentField
    have currentParentOwned := maintainedHistory_existingOwner storage parentOwned (sourceRebuildWhile_history storage loop)
    obtain ⟨object,typed⟩ := current.core.live _ _ currentParentOwned
    exact sourceParentEntryOrder_ofFrames loopOrdering (allocateOwned_existingObjects returnTuple _ _ typed)
      (fun _ _ => allocation_entryAt current returnTuple)

end LNF.Reducible.DfsD3
