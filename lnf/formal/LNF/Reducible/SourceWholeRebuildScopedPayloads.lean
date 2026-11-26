module

public import LNF.Reducible.SourceRebuildScopedLoopPayloads
import LNF.Reducible.SourceWholeRebuildPendingStack
import LNF.Reducible.SourceRebuildSetupSeedRootCoverage

public section

/-! Whole actual native rebuild obtains its scoped payload domain from arbitrary
    live input, actual setup/constructor, and executed loop/return allocation. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildSetup_scopedChildPayloadLabelDomain {N : Type u}
    {baseline : Heap} {label : N → Int} {root : N} {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have filtered := sourceRebuildScopedChildPayloadLabelDomain_allocate domain (by intro node equal; cases equal) filterList
    have combined := sourceRebuildScopedChildPayloadLabelDomain_allocate filtered (by intro node equal; cases equal) concatenate
    have tupled := sourceRebuildScopedChildPayloadLabelDomain_allocate combined (by intro node equal; cases equal) initialTuple
    have stacked := sourceRebuildScopedChildPayloadLabelDomain_allocate tupled (by intro node equal; cases equal) initialStack
    exact sourceRebuildScopedChildPayloadLabelDomain_allocate stacked (by intro node equal; cases equal) initialVisited

theorem sourceBackendSeed_scopedChildPayloadLabelDomain {N : Type u}
    {baseline : Heap} {label : N → Int} {root : N} {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {nativeRoot : Int} {check depth : Bool} {intervals reverse : Nat}
    (domain : SourceRebuildScopedChildPayloadLabelDomain baseline before label root)
    (run : SourceBackendSeedRun layout nativeRoot check depth intervals reverse before after) :
    SourceRebuildScopedChildPayloadLabelDomain baseline after label root := by
  cases run with
  | seed tree clock =>
    have treeDomain := sourceTreeConstructor_scopedChildPayloadLabelDomain domain tree
    cases clock with
    | dictionaries interval rev =>
      have intervalDomain := sourceRebuildScopedChildPayloadLabelDomain_allocate treeDomain (by intro node equal; cases equal) interval
      exact sourceRebuildScopedChildPayloadLabelDomain_allocate intervalDomain (by intro node equal; cases equal) rev

theorem sourceWholeRebuild_scopedChildPayloadLabelDomain {V : Type u}
    {before after : OwnedHeap} {treeLayout : TreeConstructorLayout}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {sources allsources stack visited intervals reverse : Nat}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap layout.dictionary = some (.dictionary entries keys))
    (real : ∀ value ∈ sourceValues ++ (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer,
      ∃ node : V, value = .integer (layout.label (some node)))
    (run : SourceWholeRebuildRun treeLayout sources layout.dictionary allsources stack visited intervals reverse none before after) :
    SourceRebuildScopedChildPayloadLabelDomain before.heap after layout.label none := by
  cases run with
  | @rebuild controls constructed looped finalState finalTime returnedTuple setup seed loop returnTuple =>
    obtain ⟨controlsLive,controlsRegistry⟩ := sourceRebuildSetup_registry live registry setup
    obtain ⟨_,controlsRootOwner⟩ := sourceRebuildSetup_rootListOwned live setup
    have seedFrame := (sourceBackendSeed_privateFrame controlsLive seed).2
    have constructedReads := graphPayloadFrame_semanticGraphReads controlsRegistry
      (sourceRebuildSetup_semanticGraphReads reads setup) (graphPayloadFrame_private seedFrame)
    have storage := sourceRebuildSetupSeed_maintained live registry setup seed
    have rootOwner := (seedFrame allsources 8 controlsRootOwner).2.trans controlsRootOwner
    have controlsRoots := sourceRebuildSetup_rootListContents sourceTyped dictionaryTyped setup
    have constructedRoots := (seedFrame allsources 8 controlsRootOwner).1.trans controlsRoots
    have visitedOwner := sourceRebuildSetupSeed_visitedOwner live setup seed
    have empty := sourceRebuildSetupSeed_emptyVisited live setup seed
    obtain ⟨tuple,pending⟩ := sourceRebuildSetupSeed_pendingStack live setup seed
    have semantic : SourceRebuildSemanticPendingRows constructed layout allsources [(tuple,0,.none)] := by
      intro row member
      have same : row = (tuple,0,.none) := by simpa only [List.mem_singleton] using member
      subst row
      exact ⟨none,virtualLabel.symm,Or.inl rfl⟩
    obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
    have childField : readAttribute constructed.heap (.reference treeLayout.tree) "succ" = some (.reference treeLayout.successors) := by
      simp [readAttribute,attributes,constructorAttributes,attributePut]
    have initial := sourceRebuildScopedChildPayloadLabelDomain_initial (label := layout.label) (root := none) live
    have controlsDomain := sourceRebuildSetup_scopedChildPayloadLabelDomain initial setup
    have constructedDomain := sourceBackendSeed_scopedChildPayloadLabelDomain controlsDomain seed
    have loopDomain := sourceRebuildWhile_scopedChildPayloadLabelDomain storage constructedDomain constructedReads virtualLabel
      rootOwner constructedRoots real visitedOwner empty pending semantic childField loop
    exact sourceRebuildScopedChildPayloadLabelDomain_allocate loopDomain (by intro node equal; cases equal) returnTuple

end LNF.Reducible.DfsD3
