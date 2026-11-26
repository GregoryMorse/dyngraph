module

public import LNF.Reducible.SourceRebuildTraversalGraph
import LNF.Reducible.SourceDfsRebuildRun
import LNF.Reducible.SourceRebuildSemanticSources

public section

/-! Semantic graph protection through the actual complete finite native rebuild.
    Setup and seed derive visited ownership; no AFTER read or frame is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildSetupSeed_visitedOwner {before controls constructed : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    constructed.owners visited = some privateVisitedRole := by
  have controlsLive := (sourceRebuildSetup_rootListOwned live setup).1
  have owned : controls.owners visited = some privateVisitedRole := by
    cases setup with
    | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
      exact (allocateOwned_new_role initialVisited).1
  exact ((sourceBackendSeed_privateFrame controlsLive seed).2 visited 3 owned).2.trans owned

theorem sourceWholeRebuild_semanticGraphReads {V : Type u} {before after : OwnedHeap}
    {treeLayout : TreeConstructorLayout} {layout : GraphSourceLayout (Option V)}
    {successors : Option V → List (Option V)}
    {sources allsources stack visited intervals reverse : Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors)
    (run : SourceWholeRebuildRun treeLayout sources layout.dictionary allsources stack visited intervals reverse none
      before after) : GraphInputReads after.heap layout none successors := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    obtain ⟨controlsLive, controlsRegistry⟩ := sourceRebuildSetup_registry live registry setup
    have controlsReads := sourceRebuildSetup_semanticGraphReads reads setup
    have seedFrame := graphPayloadFrame_private (sourceBackendSeed_privateFrame controlsLive seed).2
    have constructedReads := graphPayloadFrame_semanticGraphReads controlsRegistry controlsReads seedFrame
    have constructedStorage := sourceRebuildSetupSeed_maintained live registry setup seed
    have visitedOwner := sourceRebuildSetupSeed_visitedOwner live setup seed
    have loopReads := sourceRebuildWhile_semanticGraphReads constructedStorage constructedReads visitedOwner loop
    exact graphInputReads_existingObjects loopReads (allocateOwned_existingObjects returnTuple)

end LNF.Reducible.DfsD3
