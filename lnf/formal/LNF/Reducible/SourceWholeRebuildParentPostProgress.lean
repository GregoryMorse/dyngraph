module

public import LNF.Reducible.SourceRebuildWhileParentPostProgress
import LNF.Reducible.SourceRebuildSeedConstructedKeys
import LNF.Reducible.SourceWholeRebuildCompletedPosts

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceWholeRebuild_parentPostProgress {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    SourceRebuildParentPostProgress after.heap layout.parents intervals := by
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
    have history := sourceRebuildWhile_parentPostProgress storage header view parentTyped sameKeys
      pending unique ordered openRows (sourceBackendSeed_intervalPayloadBelow seed) (sourceBackendSeed_intervalVisitedKeys seed)
      (sourceBackendSeed_parentPostProgress seed) keyRows visitedOwned visitedTyped keys (Or.inr rfl) loop
    have current := sourceRebuildWhile_maintained storage loop
    obtain ⟨parentData,parentOrder,currentParent⟩ := maintainedHistory_dictionaryType ⟨_,_,parentTyped⟩
      (sourceRebuildWhile_history storage loop)
    exact sourceRebuildAllocation_parentPostProgress current currentParent history returnTuple

theorem sourceWholeRebuild_parentPostStrict {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse none before after) :
    ∀ child parent stamp,
      readSubscript after.heap (.reference layout.parents) (.integer child) = some (.integer parent) →
      SourceIntervalPostAt after.heap intervals child stamp →
      ∃ parentStamp, SourceIntervalPostAt after.heap intervals parent parentStamp ∧ stamp < parentStamp := by
  have progress := sourceWholeRebuild_parentPostProgress live registry run
  have closed := sourceWholeRebuild_noUnfinishedPosts live registry run
  intro child parent stamp read post
  rcases progress child parent stamp read post with unfinished | completed
  · exact False.elim (closed parent unfinished)
  · exact completed

end LNF.Reducible.DfsD3
