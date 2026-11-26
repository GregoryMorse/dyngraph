module

public import LNF.Reducible.SourceDfsDeletionSelectorReads

public section

/-! Actual locateNextTrigger storage effects: unused fresh cache, computed
    readonly selector, current reverse/parent reads, guarded remove plus BOTH
    ordered-add directions, then actual readonly LCA. Selector correctness
    and D2 counterexamples are not altered or assumed away. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceLocateNextTriggerRun (tree children intervals reverse pred vc : Nat)
    (source target : Int) (trigger previousRoot : Option Int) (before : OwnedHeap) : Int → Int → OwnedHeap → Prop where
  | locate {cached : OwnedHeap} {removed after : Heap} {cache : Nat} {selected : DeletionSelectorCandidate}
      {previous parent root : Int} {dictionary : Value} {nextRoot : Int}
      (cacheAllocate : allocateOwned before cache (.privateStorage 20) (.dictionary (fun _ => none) []) = some cached)
      (selection : deletionLocateCandidate cached.heap tree intervals pred vc target trigger = some selected)
      (reverseRead : readSubscript cached.heap (.reference reverse) (.integer (selected.earliest - 1)) = some (.integer previous))
      (parentField : readAttribute cached.heap (.reference tree) "pred" = some dictionary)
      (parentRead : readSubscript cached.heap dictionary (.integer selected.trigger) = some (.integer parent))
      (remove : SourceDefaultTreeRemoveEdgeRun cached.heap tree parent selected.trigger root removed)
      (add : SourceDefaultOrderedTreeAddRun
        (if previous = selected.parent then .first else .after previous) removed tree selected.parent selected.trigger root after)
      (lca : HeapTreeLcaRun after (.reference tree) (.integer (previousRoot.getD source)) (.integer selected.parent) (.integer nextRoot)) :
      SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before
        selected.trigger nextRoot ⟨after, cached.owners⟩

theorem sourceLocateNextTrigger_maintainedHistory {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  cases run with
  | locate cacheAllocate selection reverseRead parentField parentRead remove add lca =>
    have cached := maintainedStorage_allocate storage cacheAllocate
    have removes := sourceTreeRemoveEdge_history cached remove
    have adds := sourceOrderedTreeAdd_maintainedHistory (maintainedHistory_projection cached removes) add
    exact .allocate cacheAllocate (maintainedBackendHistory_trans removes adds)

theorem sourceLocateNextTrigger_maintained {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) :
    MaintainedBackendStorage after tree children intervals reverse graph :=
  maintainedHistory_projection storage (sourceLocateNextTrigger_maintainedHistory storage run)

theorem sourceLocateNextTrigger_sourceHistory {before after : OwnedHeap}
    {tree children intervals reverse graph pred vc : Nat} {source target nextTrigger nextRoot : Int} {trigger previousRoot : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceLocateNextTriggerRun tree children intervals reverse pred vc source target trigger previousRoot before nextTrigger nextRoot after) :
    SourceMaintainedHistory tree children intervals reverse graph before after :=
  sourceMaintainedHistory_ofPrimitives (sourceLocateNextTrigger_maintainedHistory storage run)

end LNF.Reducible.DfsD3
