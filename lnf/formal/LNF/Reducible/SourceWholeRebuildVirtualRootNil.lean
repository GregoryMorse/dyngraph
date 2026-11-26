module

public import LNF.Reducible.SourceRebuildScanVirtualRootNil
import LNF.Reducible.SourceWholeRebuildPendingStack

public section

/-! Actual seed, popped semantic pending rows, native while and return allocation
    preserve the virtual-root Python None parent entry, with no AFTER oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildWhile_virtualRootNil {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse allsources stack visited : Nat} {time finalTime : Int}
    {before after : OwnedHeap} {rootValues previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse layout.dictionary)
    (domain : SourceRebuildVirtualRootNil before.heap tree)
    (reads : GraphInputReads before.heap layout none successors)
    (virtualLabel : layout.label none = 0)
    (rootOwned : before.owners allsources = some (.privateStorage 8))
    (roots : before.heap allsources = some (.array rootValues))
    (real : ∀ value ∈ rootValues, ∃ node : V, value = .integer (layout.label (some node)))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (pending : SourceRebuildPendingStack before stack rows)
    (semantic : SourceRebuildSemanticPendingRows before layout allsources rows)
    (field : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildWhileRun tree children intervals reverse layout.dictionary allsources stack visited none
      time before finalTime after) :
    SourceRebuildVirtualRootNil after.heap tree := by
  induction run generalizing previous rows with
  | done guard => exact domain
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime
      length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,tupleAddress,decomposition,tupleEqual,poppedPending,poppedSemantic,poppedRow⟩ :=
      sourceRebuildSemanticPendingRows_pop pending semantic pop nodeRead preRead
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have poppedDomain := sourceRebuildVirtualRootNil_array domain mutation
    have poppedReads := arrayMutation_semanticGraphReads reads mutation
    have poppedVisited : popped visited = some (.set previous) :=
      (arrayMutation_setObjectFrame mutation visited previous visitedTyped).trans visitedTyped
    have rootSeparate := storage_roles_separate _ allsources stack (.privateStorage 8)
      privateStackRole rootOwned pending.owned (by decide)
    have poppedRoots := (callerArrayPop_addressFrame rootSeparate pop).trans roots
    obtain ⟨active,label,shape⟩ := poppedRow
    dsimp only at label shape
    rw [label] at prepare scan
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedDomain := sourceRebuildPrepare_virtualRootNil poppedStorage poppedDomain prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedReads := sourceRebuildPrepare_semanticGraphReads poppedStorage poppedReads visitedOwned prepare
    have preparedVisitedOwned := maintainedHistory_existingOwner poppedStorage visitedOwned prepareHistory
    obtain ⟨current,currentVisited,membership,clock⟩ := sourceRebuildPrepare_visitedMembership poppedVisited prepare
    obtain ⟨preparedRootOwned,preparedRoots⟩ := sourceRebuildPrepare_rootListFrame poppedStorage rootOwned poppedRoots prepare
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    have preparedSemantic := sourceRebuildSemanticPendingRows_prepare poppedSemantic prepare
    have preparedActive : ∃ address index, nextPre = .reference address ∧
        prepared.owners address = some (.privateStorage 11) ∧
        prepared.heap address = some (.array [sourceRebuildSemanticReceiver layout allsources active,.integer index]) := by
      rcases shape with none | ⟨address,index,equal,owned,typed⟩
      · rw [none] at prepare
        cases active with
        | none =>
          have rootPrepare := prepare
          rw [virtualLabel] at rootPrepare
          obtain ⟨clock,address,equal,typed,contents⟩ := sourceRebuildRootPrepare_realCursor poppedRoots rootPrepare
          obtain ⟨ownedAddress,receiver,index,ownedEqual,owned,ownedTyped⟩ :=
            sourceRebuildPendingCursor_prepare (Or.inl rfl) rootPrepare
          have same : ownedAddress = address := Value.reference.inj (ownedEqual.symm.trans equal)
          subst ownedAddress
          exact ⟨address,0,equal,owned,typed⟩
        | some entered =>
          obtain ⟨clock,address,equal,owned,typed,afterReads,inserted,debt⟩ :=
            sourceRebuildPendingSemanticFrontier_prepare poppedStorage poppedReads virtualLabel visitedOwned poppedVisited prepare
          exact ⟨address,0,equal,owned,typed⟩
      · rw [equal] at prepare
        have preparedEqual : nextPre = .reference address := by
          cases prepare with
          | fresh pending clock iterator => cases pending
          | resume initialized => rfl
        obtain ⟨preparedOwner,preparedTyped⟩ := sourceRebuildPrepare_existingCursorFrame (before := ⟨popped,before.owners⟩) owned typed prepare
        exact ⟨address,index,preparedEqual,preparedOwner,preparedTyped⟩
    obtain ⟨address,index,equal,cursorOwned,cursorTyped⟩ := preparedActive
    rw [equal] at scan
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse layout.dictionary before ⟨popped,before.owners⟩ :=
      .array mutation (.done _)
    have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
    dsimp only at first
    have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
    dsimp only at second
    have preparedField : readAttribute prepared.heap (.reference tree) "succ" = some (.reference children) := by
      simpa only [readAttribute,second,first] using field
    have scanResult : ∃ finalRows, SourceRebuildPendingStack iterated stack finalRows ∧
        SourceRebuildSemanticPendingRows iterated layout allsources finalRows ∧
        SourceRebuildVirtualRootNil iterated.heap tree := by
      cases active with
      | none =>
        have rootScan := scan
        rw [virtualLabel] at rootScan
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildRootScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots real preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        have afterDomain := sourceRebuildRootScan_virtualRootNil
          preparedStorage preparedDomain virtualLabel layout.injective cursorOwned cursorTyped preparedRootOwned preparedRoots real rootScan
        exact ⟨shapeRows,shapePending,afterSemantic,afterDomain⟩
      | some entered =>
        obtain ⟨shapeRows,shapePending,afterSemantic⟩ := sourceRebuildScan_semanticPendingRows
          preparedStorage preparedReads preparedRootOwned preparedRoots preparedPending preparedSemantic cursorOwned cursorTyped
          preparedField scan
        have afterDomain := sourceRebuildScan_virtualRootNil
          preparedStorage preparedDomain preparedReads virtualLabel cursorOwned cursorTyped scan
        exact ⟨shapeRows,shapePending,afterSemantic,afterDomain⟩
    obtain ⟨iteratedRows,iteratedPending,iteratedSemantic,iteratedDomain⟩ := scanResult
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    have iteratedReads := sourceRebuildScan_semanticGraphReads preparedStorage preparedReads scan
    have iteratedVisitedOwned := maintainedHistory_existingOwner preparedStorage preparedVisitedOwned scanHistory
    have iteratedVisited := (sourceRebuildScan_visitedFrame scan visited current currentVisited).trans currentVisited
    obtain ⟨iteratedRootOwned,iteratedRoots⟩ := sourceRebuildScan_rootListFrame preparedStorage preparedRootOwned preparedRoots
      preparedPending.owned cursorOwned cursorTyped preparedField scan
    have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
    exact ih iteratedStorage iteratedDomain iteratedReads iteratedRootOwned iteratedRoots iteratedVisitedOwned iteratedVisited
      iteratedPending iteratedSemantic (by simpa only [readAttribute,third,second,first] using field)


theorem sourceTreeConstructor_virtualRootNil {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {check depth : Bool}
    (run : SourceTreeConstructorRun layout 0 check depth before after) :
    SourceRebuildVirtualRootNil after.heap layout.tree := by
  obtain ⟨order,attributes⟩ := sourceTreeConstructor_attributes run
  let view : ParentDictionaryView after.heap (.reference layout.tree) :=
    ⟨layout.parents,_,[0],(sourceTreeConstructor_payloads run).2.2.1,
      by cases depth <;> simp [readAttribute,attributes,constructorAttributes,attributePut]⟩
  exact ⟨view,by simp [view]⟩

theorem sourceBackendSeed_virtualRootNil {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout 0 check depth intervals reverse before after) :
    SourceRebuildVirtualRootNil after.heap layout.tree := by
  cases run with
  | seed tree clock =>
    have domain := sourceTreeConstructor_virtualRootNil tree
    obtain ⟨order,attributes⟩ := sourceTreeConstructor_attributes tree
    cases clock with
    | dictionaries interval rev =>
      have intervalAttributes := (allocateOwned_existingObjects interval _ _ attributes).trans attributes
      exact sourceRebuildVirtualRootNil_allocate ⟨_,order,intervalAttributes⟩
        (sourceRebuildVirtualRootNil_allocate ⟨_,order,attributes⟩ domain interval) rev

theorem sourceWholeRebuild_virtualRootNil {V : Type u}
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
    SourceRebuildVirtualRootNil after.heap treeLayout.tree := by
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
    have constructedDomain := sourceBackendSeed_virtualRootNil seed
    have loopDomain := sourceRebuildWhile_virtualRootNil storage constructedDomain constructedReads virtualLabel
      rootOwner constructedRoots real visitedOwner empty pending semantic childField loop
    have loopStorage := sourceRebuildWhile_maintained storage loop
    exact sourceRebuildVirtualRootNil_allocate loopStorage.core.fields.attributes loopDomain returnTuple


end LNF.Reducible.DfsD3
