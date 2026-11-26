module

public import LNF.Reducible.SourceRebuildRootScanContinuation

public section

/-! Bind first-root continuation to actual setup, seed, pop and preparation.
    Only ordinary BEFORE graph registry/live/typed source inputs are premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildSetupSeed_stackOwner {before controls constructed : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    (live : StorageLive before)
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed) :
    constructed.owners stack = some (.privateStorage 2) := by
  obtain ⟨controlsLive,rootOwner⟩ := sourceRebuildSetup_rootListOwned live setup
  obtain ⟨tuple,tupleOwner,tupleTyped,stackOwner,stackTyped,different,rootDifferent⟩ :=
    sourceRebuildSetup_initialStack live setup
  exact ((sourceBackendSeed_privateFrame controlsLive seed).2 stack 2 stackOwner).2.trans stackOwner

theorem sourceRebuildSetupSeed_whileFirstRootContinuation
    {before controls constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat}
    {entries : Int → Option Value} {keys : List Int} {finalTime : Int}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (sourceTyped : before.heap sources = some (.array [.integer 1]))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
    (loop : SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
      1 constructed finalTime after) :
    ∃ (iterated : OwnedHeap) (address : Nat) (popped : Heap)
      (prepared nextIterated : OwnedHeap) (childCursor : Value) (parentTuple : Nat) (nextTime : Int),
      readSubscript iterated.heap (.reference layout.parents) (.integer 1) = some (.integer 0) ∧
      popped parentTuple = some (.array [.integer 0,.reference address]) ∧
      popped stack = some (.array [.reference parentTuple]) ∧
      SourceRebuildPrepareRun intervals reverse graph allsources visited none 1 2 .none
        ⟨popped,iterated.owners⟩ childCursor 3 prepared ∧
      SourceRebuildScanRun layout.tree layout.successors intervals reverse graph stack visited none
        1 3 childCursor 0 prepared nextTime nextIterated ∧
      SourceRebuildWhileRun layout.tree layout.successors intervals reverse graph allsources stack visited none
        nextTime nextIterated finalTime after := by
  have storage := sourceRebuildSetupSeed_maintained live registry setup seed
  have stackOwner := sourceRebuildSetupSeed_stackOwner live setup seed
  obtain ⟨attributeOrder,attributes⟩ := sourceBackendSeed_attributes seed
  cases loop with
  | done guard =>
    obtain ⟨tuple,tupleTyped,stackTyped,different,rootDifferent⟩ := sourceRebuildSetupSeed_initialStack live setup seed
    simp [sourceArrayLength,stackTyped] at guard
  | @step before prepared iterated after popped tuple pre nextPre size node time preparedTime nextTime finalTime length notEmpty pop nodeRead preRead prepare scan tail =>
    obtain ⟨nodeZero,preNone,stackEmpty,contents⟩ :=
      sourceRebuildSetupSeed_firstPopRoot live sourceTyped dictionaryTyped setup seed pop nodeRead preRead
    subst_vars
    have mutation := rebuildArrayPop_mutation pop
    have poppedStorage := maintainedStorage_array storage mutation
    have poppedFrame := maintainedHistory_attributeFrame (children := layout.successors)
      (intervals := intervals) (reverse := reverse) (graph := graph) attributes
      (MaintainedBackendHistory.array mutation (.done _))
    have poppedAttributes := poppedFrame.trans attributes
    have history := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage history
    have preparedAttributes := (maintainedHistory_attributeFrame poppedAttributes history).trans poppedAttributes
    obtain ⟨preparedOwner,preparedEmpty⟩ :=
      sourceRebuildPrepare_privateStack (before := ⟨popped,constructed.owners⟩) stackOwner stackEmpty prepare
    have rootRead : readAttribute prepared.heap (.reference layout.tree) "virtual_root" = some (.integer 0) := by
      simp [readAttribute,preparedAttributes,constructorAttributes,attributePut]
    have parentRead : readAttribute prepared.heap (.reference layout.tree) "pred" = some (.reference layout.parents) := by
      simp [readAttribute,preparedAttributes,constructorAttributes,attributePut]
    obtain ⟨current,visitedTyped,membership⟩ := sourceRebuildSetupSeed_firstVisitedRoot live setup seed pop prepare
    obtain ⟨clock,address,receiver,cursorTyped,rootTyped⟩ := sourceRebuildRootPrepare_realCursor contents prepare
    have clockTwo := clock
    change _ = (2 : Int) at clockTwo
    subst_vars
    obtain ⟨scanTime,parentValue,poppedChild,preparedChild,nextIterated,childCursor,parentTuple,nextTime,
      parentTupleTyped,parentStack,childPrepare,childScan,childTail⟩ :=
      sourceRebuildRootScan_firstRealRoot_childWhile preparedStorage preparedOwner preparedEmpty rootRead parentRead
        (by simpa using rootTyped) cursorTyped visitedTyped membership scan tail
    exact ⟨_,address,poppedChild,preparedChild,nextIterated,childCursor,parentTuple,nextTime,
      parentValue,parentTupleTyped,parentStack,by simpa using childPrepare,by simpa using childScan,childTail⟩

end LNF.Reducible.DfsD3
