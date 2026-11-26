module

public import LNF.Reducible.SourceRebuildWhileRootDebt

public section

/-! Actual setup, seed, initial pop and fresh root preparation establish the
    native root scan/while coverage domain. No AFTER cursor/list oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildSetupSeed_whileRootCoverage {V : Type u}
    {before controls constructed after : OwnedHeap} {treeLayout : TreeConstructorLayout}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {sources allsources stack visited intervals reverse : Nat} {finalTime : Int}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
    (live : StorageLive before) (registry : GraphCellRegistry before layout.dictionary)
    (reads : GraphInputReads before.heap layout none successors) (virtualLabel : layout.label none = 0)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap layout.dictionary = some (.dictionary entries keys))
    (real : ∀ value ∈ sourceValues ++ (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer,
      ∃ node : V, value = .integer (layout.label (some node)))
    (setup : SourceRebuildSetupRun sources layout.dictionary allsources stack visited before controls)
    (seed : SourceBackendSeedRun treeLayout 0 false false intervals reverse controls constructed)
    (loop : SourceRebuildWhileRun treeLayout.tree treeLayout.successors intervals reverse layout.dictionary allsources stack visited none
      1 constructed finalTime after) :
    ∀ candidate, .integer candidate ∈ sourceValues ++
      (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer →
      nativeIntSetContains after.heap (.reference visited) candidate = some true := by
  obtain ⟨controlsLive,controlsRegistry⟩ := sourceRebuildSetup_registry live registry setup
  obtain ⟨_,controlsRootOwner⟩ := sourceRebuildSetup_rootListOwned live setup
  have seedFrame := (sourceBackendSeed_privateFrame controlsLive seed).2
  have constructedReads := graphPayloadFrame_semanticGraphReads controlsRegistry
    (sourceRebuildSetup_semanticGraphReads reads setup) (graphPayloadFrame_private seedFrame)
  have storage := sourceRebuildSetupSeed_maintained live registry setup seed
  have rootOwner := (seedFrame allsources 8 controlsRootOwner).2.trans controlsRootOwner
  have stackOwner := sourceRebuildSetupSeed_stackOwner live setup seed
  have visitedOwner := sourceRebuildSetupSeed_visitedOwner live setup seed
  obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
  cases loop with
  | done guard =>
    obtain ⟨tuple,tupleTyped,stackTyped,different,rootDifferent⟩ := sourceRebuildSetupSeed_initialStack live setup seed
    simp [sourceArrayLength,stackTyped] at guard
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail =>
    obtain ⟨nodeZero,preNone,stackEmpty,contents⟩ :=
      sourceRebuildSetupSeed_firstPopRoot live sourceTyped dictionaryTyped setup seed pop nodeRead preRead
    rw [nodeZero,preNone] at prepare
    rw [nodeZero] at scan
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have poppedReads := arrayMutation_semanticGraphReads constructedReads mutation
    have poppedHistory : MaintainedBackendHistory treeLayout.tree treeLayout.successors intervals reverse layout.dictionary
        constructed ⟨popped,constructed.owners⟩ := .array mutation (.done _)
    have poppedAttributes := (maintainedHistory_attributeFrame attributes poppedHistory).trans attributes
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedReads := sourceRebuildPrepare_semanticGraphReads poppedStorage poppedReads visitedOwner prepare
    have preparedRootOwner := maintainedHistory_existingOwner poppedStorage rootOwner prepareHistory
    have preparedVisitedOwner := maintainedHistory_existingOwner poppedStorage visitedOwner prepareHistory
    have preparedAttributes := (maintainedHistory_attributeFrame poppedAttributes prepareHistory).trans poppedAttributes
    have field : readAttribute prepared.heap (.reference treeLayout.tree) "succ" = some (.reference treeLayout.successors) := by
      simp [readAttribute,preparedAttributes,constructorAttributes,attributePut]
    obtain ⟨preparedStackOwner,preparedEmpty⟩ := sourceRebuildPrepare_privateStack
      (before := ⟨popped,constructed.owners⟩) stackOwner stackEmpty prepare
    have preparedPending : SourceRebuildPendingStack prepared stack [] := by
      refine ⟨preparedStackOwner,?_,?_,?_⟩
      · simpa using preparedEmpty
      · intro row member; cases member
      · intro row member; cases member
    have preparedSemantic : SourceRebuildSemanticPendingRows prepared layout allsources [] := by
      intro row member; cases member
    obtain ⟨current,currentVisited,membership⟩ := sourceRebuildSetupSeed_firstVisitedRoot live setup seed pop prepare
    obtain ⟨clock,address,equal,cursorTyped,preparedRoots⟩ := sourceRebuildRootPrepare_realCursor contents prepare
    have cursorOwner : prepared.owners address = some (.privateStorage 11) := by
      cases prepare with
      | fresh pending enter iterator =>
        obtain ⟨other,receiver,otherEqual,owner,otherTyped,fresh⟩ := sourceRebuildPre_nativeCursorOwned iterator
        have same : other = address := Value.reference.inj (otherEqual.symm.trans equal)
        simpa only [same] using owner
      | resume initialized => exact False.elim (initialized rfl)
    rw [equal] at scan
    exact sourceRebuildRootScanWhile_rootCoverage preparedStorage preparedReads virtualLabel preparedRootOwner
      preparedRoots real preparedVisitedOwner currentVisited preparedPending preparedSemantic cursorOwner cursorTyped field
      (by simpa only [virtualLabel] using scan) tail

theorem sourceWholeRebuild_rootCoverage {V : Type u}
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
    ∀ candidate, .integer candidate ∈ sourceValues ++
      (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer →
      nativeIntSetContains after.heap (.reference visited) candidate = some true := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    have coverage := sourceRebuildSetupSeed_whileRootCoverage live registry reads virtualLabel sourceTyped dictionaryTyped real setup seed loop
    have empty := sourceRebuildSetupSeed_emptyVisited live setup seed
    obtain ⟨current,typed,monotone⟩ := sourceRebuildWhile_visitedMonotone empty loop
    have frame := (allocateOwned_existingObjects returnTuple visited (.set current) typed).trans typed
    intro candidate member
    simpa only [nativeIntSetContains,frame,typed] using coverage candidate member

end LNF.Reducible.DfsD3
