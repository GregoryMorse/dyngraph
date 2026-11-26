module

public import LNF.Reducible.SourceRebuildWhileIntervalAncestry
import LNF.Reducible.SourceRebuildSeedConstructedKeys
import LNF.Reducible.SourceWholeRebuildCompletedPosts

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceWholeRebuild_intervalAncestry {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceIntervalAncestry after.heap layout.parents intervals := by
  cases run with
  | @rebuild controls constructed looped after finalTime returnedTuple setup seed loop returnTuple =>
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    obtain ⟨tuple,header,view,parentTyped,sameKeys,pending,keyRows,visitedOwned,visitedTyped,keys⟩ :=
      sourceRebuildSeed_constructedKeys live setup seed
    have unique : SourceRebuildPendingDistinct [(tuple,0,.none)] := by
      simp [SourceRebuildPendingDistinct]
    have ordered : SourceRebuildPendingParentChain constructed.heap layout.parents [(tuple,0,.none)] := by
      simp [SourceRebuildPendingParentChain,SourceRebuildPendingParentChainFrom,readSubscript,parentTyped]
    have openRows : SourceRebuildPendingOpenRows constructed.heap intervals [(tuple,0,.none)] := by
      intro row member ready
      have same : row = (tuple,0,Value.none) := by simpa using member
      subst row
      exact False.elim (ready rfl)
    have coverage : SourceRebuildPendingPostCoverage constructed.heap intervals [(tuple,0,.none)] := by
      intro candidate unfinished
      exact False.elim (sourceBackendSeed_noUnfinishedPosts seed candidate unfinished)
    have history := sourceRebuildWhile_intervalAncestry storage header view parentTyped sameKeys
      pending unique ordered openRows (sourceBackendSeed_intervalPayloadBelow seed) coverage
      (sourceBackendSeed_intervalAncestry seed) keyRows visitedOwned visitedTyped keys (Or.inr rfl) loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨parentData,parentOrder,currentParent⟩ := maintainedHistory_dictionaryType ⟨_,_,parentTyped⟩
      (sourceRebuildWhile_history storage loop)
    exact sourceRebuildAllocation_intervalAncestry current currentParent history returnTuple

end LNF.Reducible.DfsD3
