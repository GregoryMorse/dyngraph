module

public import LNF.Reducible.SourceRebuildWhileOrderedBrackets
import LNF.Reducible.SourceRebuildSeedConstructedKeys
import LNF.Reducible.SourceWholeRebuildCompletedPosts

public section
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceWholeRebuild_orderedBrackets {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceRebuildOrderedBrackets after.heap intervals := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    have unique : SourceRebuildPendingDistinct [(tuple,0,.none)] := by
      simp [SourceRebuildPendingDistinct]
    have ordered : SourceRebuildPendingEntryOrder constructed.heap intervals [(tuple,0,.none)] := by
      simp [SourceRebuildPendingEntryOrder]
    have openRows : SourceRebuildPendingOpenRows constructed.heap intervals [(tuple,0,.none)] := by
      intro row member ready
      have equal : row = (tuple,0,Value.none) := by simpa using member
      subst row
      exact False.elim (ready rfl)
    have coverage : SourceRebuildPendingPostCoverage constructed.heap intervals [(tuple,0,.none)] := by
      intro candidate unfinished
      exact False.elim (sourceBackendSeed_noUnfinishedPosts seed candidate unfinished)
    have loopBrackets := sourceRebuildWhile_orderedBrackets storage header view parentTyped sameKeys
      pending unique ordered (sourceBackendSeed_intervalPayloadBelow seed) openRows coverage
      (sourceBackendSeed_orderedBrackets seed) keyRows visitedOwned visitedTyped keys (Or.inr rfl) loop
    have current := sourceRebuildWhile_maintained storage loop
    exact sourceRebuildOrderedBrackets_ofFrames loopBrackets
      (fun _ _ => (sourceRebuildAllocation_entryAt_iff current returnTuple).mp)
      (fun _ _ => (sourceRebuildAllocation_postAt_iff current returnTuple).mp)
      (fun _ => (sourceRebuildAllocation_unfinishedPost_iff current returnTuple).mp)

end LNF.Reducible.DfsD3
