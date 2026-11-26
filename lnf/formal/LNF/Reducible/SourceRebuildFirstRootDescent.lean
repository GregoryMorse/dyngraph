module

public import LNF.Reducible.SourceRebuildRootScan
import LNF.Reducible.SourceCallerSeedKeyOrder
import LNF.Reducible.SourceRebuildExhaustionCoverage

public section

/-! Setup creates empty visited; actual seed/pop/preparation yields exactly
    virtual0 membership. The first native source value therefore descends. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildSetupSeed_emptyVisited {before controls constructed : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    constructed.heap visited = some (.set []) := by
  obtain ⟨controlsLive,rootOwner⟩ := sourceRebuildSetup_rootListOwned live setup
  have owner : controls.owners visited = some (.privateStorage 3) := by
    cases setup with
    | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
      exact (allocateOwned_new_role initialVisited).1
  have typed : controls.heap visited = some (.set []) := by
    cases setup with
    | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
      exact (allocateOwned_new_role initialVisited).2
  exact ((sourceBackendSeed_privateFrame controlsLive seed).2 visited 3 owner).1.trans typed

theorem sourceRebuildSetupSeed_firstVisitedRoot {before controls constructed prepared : OwnedHeap}
    {popped : Heap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    {tuple cursor : Value} {nextTime : Int}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
    (pop : arrayPopLast constructed.heap (.reference stack) = some (tuple,popped))
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none 0 1 .none
      ⟨popped,constructed.owners⟩ cursor nextTime prepared) :
    ∃ current, prepared.heap visited = some (.set current) ∧
      ∀ value, value ∈ current ↔ value = .integer 0 := by
  have empty := sourceRebuildSetupSeed_emptyVisited live setup seed
  have poppedTyped := (arrayMutation_setObjectFrame (rebuildArrayPop_mutation pop) visited [] empty).trans empty
  obtain ⟨current,typed,membership,clock⟩ := sourceRebuildPrepare_visitedMembership poppedTyped prepare
  exact ⟨current,typed,by simpa using membership⟩

private theorem nativeNext_visitedFrame {heap after : Heap} {cursor : Value}
    {localIndex : Nat} {result : Option Int}
    (run : SourceRebuildNextRun none cursor localIndex heap result after) : SetObjectFrame heap after := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact arrayMutation_setObjectFrame (arraySet_mutation advance)
  | nativeDone => exact fun _ _ _ => rfl
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildRootScan_firstRealRoot {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited allsources address localIndex : Nat}
    {time finalTime : Int} {rest current : List Value}
    (contents : before.heap allsources = some (.array (.integer 1 :: rest)))
    (cursor : before.heap address = some (.array [.reference allsources,.integer 0]))
    (visitedTyped : before.heap visited = some (.set current))
    (membership : ∀ value, value ∈ current ↔ value = .integer 0)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none
      0 time (.reference address) localIndex before finalTime after) :
    finalTime = time ∧ ∃ descentBefore : OwnedHeap,
      nativeIntSetContains descentBefore.heap (.reference visited) 1 = some false ∧
      SourceRebuildDescendRun tree children stack 0 1 (.reference address) descentBefore after ∧
      after.heap visited = some (.set current) := by
  have absent : .integer 1 ∉ current := by simp [membership]
  cases run with
  | skip next guard tail =>
    have observation := sourceRebuildNativeNext_rowObservation (values := .integer 1 :: rest) cursor
      (by simp [sourceRebuildIterable,contents]) next
    have childOne := observation.2
    simp at childOne
    have nextTyped := (nativeNext_visitedFrame next visited current visitedTyped).trans visitedTyped
    simp [nativeIntSetContains,nextTyped,← childOne,absent] at guard
  | @child localIndex before after nextHeap child next guard descend =>
    have observation := sourceRebuildNativeNext_rowObservation (values := .integer 1 :: rest) cursor
      (by simp [sourceRebuildIterable,contents]) next
    have childOne : child = 1 := by simpa using observation.2.symm
    subst child
    have nextTyped := (nativeNext_visitedFrame next visited current visitedTyped).trans visitedTyped
    exact ⟨rfl,⟨nextHeap,before.owners⟩,guard,descend,
      (sourceRebuildDescend_visitedFrame descend visited current nextTyped).trans nextTyped⟩
  | exhausted next clock =>
    have observation := sourceRebuildNativeNext_rowObservation (values := .integer 1 :: rest) cursor
      (by simp [sourceRebuildIterable,contents]) next
    simp at observation


theorem sourceRebuildSetupSeed_whileFirstDescends {before controls constructed after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {entries : Int → Option Value} {keys : List Int} {finalTime : Int}
    (live : StorageLive before)
    (sourceTyped : before.heap sources = some (.array [.integer 1]))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
    (loop : SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
      1 constructed finalTime after) :
    ∃ (iterated descentBefore : OwnedHeap) (cursor : Value),
      nativeIntSetContains descentBefore.heap (.reference visited) 1 = some false ∧
      SourceRebuildDescendRun layout.tree layout.successors stack 0 1 cursor descentBefore iterated ∧
      SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
        2 iterated finalTime after := by
  cases loop with
  | done guard =>
    obtain ⟨tuple,tupleTyped,stackTyped,different,rootDifferent⟩ := sourceRebuildSetupSeed_initialStack live setup seed
    simp [sourceArrayLength,stackTyped] at guard
  | step length notEmpty pop nodeRead preRead prepare scan tail =>
    obtain ⟨nodeZero,preNone,stackEmpty,contents⟩ :=
      sourceRebuildSetupSeed_firstPopRoot live sourceTyped dictionaryTyped setup seed pop nodeRead preRead
    subst_vars
    obtain ⟨current,visitedTyped,membership⟩ := sourceRebuildSetupSeed_firstVisitedRoot live setup seed pop prepare
    obtain ⟨clock,address,receiver,cursorTyped,rootTyped⟩ := sourceRebuildRootPrepare_realCursor contents prepare
    have clockTwo := clock
    change _ = (2 : Int) at clockTwo
    subst_vars
    obtain ⟨scanTime,descentBefore,guard,descend,finalVisited⟩ :=
      sourceRebuildRootScan_firstRealRoot (by simpa using rootTyped) cursorTyped visitedTyped membership scan
    subst_vars
    exact ⟨_,descentBefore,.reference address,guard,descend,tail⟩

universe u
theorem sourceRedSeqRegistration_rebuildFirstRootDescends {V : Type u}
    {origin initialized registered seeded sourced controls constructed after : OwnedHeap}
    {layout : SourceRedSeqStateLayout} {rebuildLayout : TreeConstructorLayout}
    {nodes : List Int} {edges : List (V × V)} {label : Option V → Int}
    {sources allsources stack visited intervals reverse : Nat} {finalTime : Int}
    (live : StorageLive origin)
    (init : SourceRedSeqStateRun layout 1 origin initialized)
    (registration : SourceCallerInsertionRegisterLoop layout nodes initialized registered)
    (seed : SourceCallerSeedEdges label layout edges registered seeded)
    (sourceArgument : allocateOwned seeded sources (.privateStorage 7) (.array [.integer 1]) = some sourced)
    (setup : SourceRebuildSetupRun sources layout.successors allsources stack visited sourced controls)
    (backendSeed : SourceBackendSeedRun rebuildLayout 0 false false intervals reverse controls constructed)
    (loop : SourceRebuildWhileRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors
      allsources stack visited none 1 constructed finalTime after) :
    ∃ (iterated descentBefore : OwnedHeap) (cursor : Value),
      nativeIntSetContains descentBefore.heap (.reference visited) 1 = some false ∧
      SourceRebuildDescendRun rebuildLayout.tree rebuildLayout.successors stack 0 1 cursor descentBefore iterated ∧
      SourceRebuildWhileRun rebuildLayout.tree rebuildLayout.successors intervals reverse layout.successors
        allsources stack visited none 2 iterated finalTime after := by
  have initial := sourceRedSeqStateMemory_current (sourceRedSeqStateRun_memory live init)
  have memory := sourceCallerInsertionRegisterLoop_memory initial registration
  have different := Ne.symm (sourceRedSeqStateRun_graphNonalias live init).2.2.2
  have domain := sourceCallerInsertionRegisterLoop_graphDomain initial different
    (sourceRedSeqStateRun_graphDomain live init) registration
  have seededMemory := (sourceCallerSeedEdges_memoryDomain memory domain seed).1
  have sourcedLive := allocateOwned_live seededMemory.storage.core.live sourceArgument
  obtain ⟨entries,keys,typed,order,coverage⟩ := sourceRedSeqStateRegistration_seedKeyOrder live init registration seed
  have sourceTyped := (allocateOwned_new_role sourceArgument).2
  have dictionaryTyped := (allocateOwned_existingObjects sourceArgument _ _ typed).trans typed
  exact sourceRebuildSetupSeed_whileFirstDescends sourcedLive sourceTyped dictionaryTyped setup backendSeed loop

end LNF.Reducible.DfsD3
