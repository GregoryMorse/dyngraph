module

public import LNF.Reducible.SourceRebuildLoopParentLabels
import LNF.Reducible.SourceWholeRebuildScopedPayloads
import LNF.Reducible.SourceWholeRebuildPendingStack

public section

/-! Actual whole rebuild initializes and preserves the semantic parent-label range.
    Constructor, loop and return execution supply the domain; no AFTER oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceWholeRebuild_parentPayloadLabelDomain {V : Type u}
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
    SourceRebuildParentPayloadLabelDomain after.heap treeLayout.tree layout.label := by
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
    have rootRead : readAttribute constructed.heap (.reference treeLayout.tree) "virtual_root" =
        some (.integer (layout.label none)) := by
      simp [readAttribute,attributes,constructorAttributes,attributePut,virtualLabel]
    have constructedDomain := sourceBackendSeed_parentPayloadLabelDomain layout.label seed
    have loopDomain := sourceRebuildWhile_parentPayloadLabelDomain storage constructedDomain constructedReads virtualLabel
      rootOwner constructedRoots real visitedOwner empty pending semantic childField rootRead loop
    have loopStorage := sourceRebuildWhile_maintained storage loop
    exact sourceRebuildParentPayloadLabelDomain_allocate loopStorage.core.fields.attributes loopDomain returnTuple

end LNF.Reducible.DfsD3
