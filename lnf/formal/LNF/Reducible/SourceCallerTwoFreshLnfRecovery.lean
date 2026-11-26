module

public import LNF.Reducible.SourceTwoFreshDictionaryRecovery

public section

/-! Both tuple operands are evaluated before each node LNF write/delete.
    Whole caller derives each algebraic intermediate frame from source. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceLnfTwoFreshNodes_fields {before addedOne beforeTwo addedTwo beforeRemove removedOne beforeLast after : OwnedHeap}
    {layout : SourceLnfStateLayout} {one two : Int} {headers types : Int → Option Value} {headerOrder typeOrder : List Int}
    (memory : SourceLnfStateMemory before layout)
    (headerTyped : before.heap layout.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.types = some (.dictionary types typeOrder))
    (differentNodes : one ≠ two)
    (headerOne : headers one = none) (headerTwo : headers two = none) (typeOne : types one = none) (typeTwo : types two = none)
    (headerOrderOne : one ∉ headerOrder) (headerOrderTwo : two ∉ headerOrder)
    (typeOrderOne : one ∉ typeOrder) (typeOrderTwo : two ∉ typeOrder)
    (addOne : SourceLnfAddNodeRun layout.tuple one before addedOne)
    (betweenOne : SourceLnfStateFrame addedOne beforeTwo layout)
    (addTwo : SourceLnfAddNodeRun layout.tuple two beforeTwo addedTwo)
    (betweenTwo : SourceLnfStateFrame addedTwo beforeRemove layout)
    (removeOne : SourceLnfRemoveNodeCallRun layout.tuple one beforeRemove removedOne)
    (betweenDelete : SourceLnfStateFrame removedOne beforeLast layout)
    (removeTwo : SourceLnfRemoveNodeCallRun layout.tuple two beforeLast after) : SourceLnfStateFrame before after layout := by
  have memoryTwo := sourceLnfStateMemory_afterFrame (sourceLnfAddNodeRun_memory memory addOne) betweenOne
  have memoryRemove := sourceLnfStateMemory_afterFrame (sourceLnfAddNodeRun_memory memoryTwo addTwo) betweenTwo
  have different := sourceLnfStateMemory_nonalias memory (first := layout.headers) (second := layout.types)
    (firstToken := 31) (secondToken := 32) (by simp [sourceLnfStateCells]) (by simp [sourceLnfStateCells]) (by decide)
  cases addOne with
  | @add hOne tOne headedOne heapOne hReadOne tReadOne writeHOne writeTOne =>
    have hEq := Option.some.inj (hReadOne.symm.trans (sourceLnfStateMemory_tupleReads memory).2.1)
    have tEq := Option.some.inj (tReadOne.symm.trans (sourceLnfStateMemory_tupleReads memory).2.2.1)
    subst hOne; subst tOne
    cases addTwo with
    | @add hTwo tTwo headedTwo heapTwo hReadTwo tReadTwo writeHTwo writeTTwo =>
      have hEq := Option.some.inj (hReadTwo.symm.trans (sourceLnfStateMemory_tupleReads memoryTwo).2.1)
      have tEq := Option.some.inj (tReadTwo.symm.trans (sourceLnfStateMemory_tupleReads memoryTwo).2.2.1)
      subst hTwo; subst tTwo
      cases removeOne with
      | @remove hRemove tRemove deletedOne heapRemoved hReadRemove tReadRemove deleteHOne deleteTOne =>
        have hEq := Option.some.inj (hReadRemove.symm.trans (sourceLnfStateMemory_tupleReads memoryRemove).2.1)
        have tEq := Option.some.inj (tReadRemove.symm.trans (sourceLnfStateMemory_tupleReads memoryRemove).2.2.1)
        subst hRemove; subst tRemove
        have deletedMemory := sourceLnfStateMemory_dictionaryDelete memoryRemove deleteHOne
        have removedMemory := sourceLnfStateMemory_dictionaryDelete (before := ⟨deletedOne,beforeRemove.owners⟩) deletedMemory deleteTOne
        have memoryLast := sourceLnfStateMemory_afterFrame removedMemory betweenDelete
        cases removeTwo with
        | @remove hLast tLast deletedTwo heapAfter hReadLast tReadLast deleteHTwo deleteTTwo =>
          have hEq := Option.some.inj (hReadLast.symm.trans (sourceLnfStateMemory_tupleReads memoryLast).2.1)
          have tEq := Option.some.inj (tReadLast.symm.trans (sourceLnfStateMemory_tupleReads memoryLast).2.2.1)
          subst hLast; subst tLast
          have headerRecovered := dictionaryTwoFreshKeys_recover headerTyped differentNodes headerOne headerTwo headerOrderOne headerOrderTwo writeHOne
            ((betweenOne layout.headers 31 (by simp [sourceLnfStateCells])).1.trans (dictionaryWrite_addressFrame writeTOne different)) writeHTwo
            ((betweenTwo layout.headers 31 (by simp [sourceLnfStateCells])).1.trans (dictionaryWrite_addressFrame writeTTwo different)) deleteHOne
            ((betweenDelete layout.headers 31 (by simp [sourceLnfStateCells])).1.trans (dictionaryDelete_addressFrame deleteTOne different)) deleteHTwo
          have typeFirst := dictionaryWrite_addressFrame writeHOne (Ne.symm different)
          have typeRecovered := dictionaryTwoFreshKeys_recover (typeFirst.trans typeTyped) differentNodes typeOne typeTwo typeOrderOne typeOrderTwo writeTOne
            ((dictionaryWrite_addressFrame writeHTwo (Ne.symm different)).trans (betweenOne layout.types 32 (by simp [sourceLnfStateCells])).1) writeTTwo
            ((dictionaryDelete_addressFrame deleteHOne (Ne.symm different)).trans (betweenTwo layout.types 32 (by simp [sourceLnfStateCells])).1) deleteTOne
            ((dictionaryDelete_addressFrame deleteHTwo (Ne.symm different)).trans (betweenDelete layout.types 32 (by simp [sourceLnfStateCells])).1) deleteTTwo
          intro address token member
          have owner := (betweenDelete address token member).2.trans ((betweenTwo address token member).2.trans (betweenOne address token member).2)
          by_cases atHeader : address = layout.headers
          · subst address
            exact ⟨(dictionaryDelete_addressFrame deleteTTwo different).trans headerRecovered,owner⟩
          · by_cases atType : address = layout.types
            · subst address
              exact ⟨typeRecovered.trans typeFirst,owner⟩
            · refine ⟨?_,owner⟩
              calc
                heapAfter address = deletedTwo address := dictionaryDelete_addressFrame deleteTTwo atType
                _ = beforeLast.heap address := dictionaryDelete_addressFrame deleteHTwo atHeader
                _ = heapRemoved address := (betweenDelete address token member).1
                _ = deletedOne address := dictionaryDelete_addressFrame deleteTOne atType
                _ = beforeRemove.heap address := dictionaryDelete_addressFrame deleteHOne atHeader
                _ = heapTwo address := (betweenTwo address token member).1
                _ = headedTwo address := dictionaryWrite_addressFrame writeTTwo atType
                _ = beforeTwo.heap address := dictionaryWrite_addressFrame writeHTwo atHeader
                _ = heapOne address := (betweenOne address token member).1
                _ = headedOne address := dictionaryWrite_addressFrame writeTOne atType
                _ = before.heap address := dictionaryWrite_addressFrame writeHOne atHeader


theorem sourceCallerTwoFreshReject_lnfFields {before first added inserted withdrawn cleaned after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    {capture : SourceLnfClosureCapture} {saved : DfsSnapshotPayload} {one two source target : Int}
    {headers types : Int → Option Value} {headerOrder typeOrder : List Int}
    (memory : SourceJointCallerMemory before layout)
    (headerTyped : before.heap layout.lnf.headers = some (.dictionary headers headerOrder))
    (typeTyped : before.heap layout.lnf.types = some (.dictionary types typeOrder))
    (differentNodes : one ≠ two)
    (headerOne : headers one = none) (headerTwo : headers two = none) (typeOne : types one = none) (typeTwo : types two = none)
    (headerOrderOne : one ∉ headerOrder) (headerOrderTwo : two ∉ headerOrder)
    (typeOrderOne : one ∉ typeOrder) (typeOrderTwo : two ∉ typeOrder)
    (firstAdd : SourceCallerInsertionRegisterRun layout one before first)
    (secondAdd : SourceCallerInsertionRegisterRun layout two first added)
    (insert : SourceCallerEdgeRun .add layout.successors layout.predecessors source target added inserted)
    (rollback : SourceRedSeqInsertionRollbackRun layout capture source target saved inserted withdrawn)
    (firstRemove : SourceCallerInsertionCleanupRun layout one withdrawn cleaned)
    (secondRemove : SourceCallerInsertionCleanupRun layout two cleaned after) : SourceLnfStateFrame before after layout.lnf := by
  obtain ⟨addBefore,addMemory,addFrame,addOne⟩ := sourceCallerInsertionRegisterRun_lnfPrefix memory firstAdd
  have firstMemory := sourceCallerInsertionRegisterRun_memory memory firstAdd
  obtain ⟨secondBefore,secondMemory,secondFrame,addTwo⟩ := sourceCallerInsertionRegisterRun_lnfPrefix firstMemory secondAdd
  have addedMemory := sourceCallerInsertionRegisterRun_memory firstMemory secondAdd
  have reads := sourceCallerEdgeRun_beforeDfsReads (sourceRedSeqInsertionRollbackRun_beforeReads rollback) insert
  have restored := sourceRedSeqInsertionRollbackRun_beforeEdgeData addedMemory reads insert rollback
  obtain ⟨removeBefore,removeMemory,removeFrame,removeOne⟩ := sourceCallerInsertionCleanupRun_lnfPrefix restored.1 firstRemove
  have cleanedMemory := sourceCallerInsertionCleanupRun_memory restored.1 firstRemove
  obtain ⟨lastBefore,lastMemory,lastFrame,removeTwo⟩ := sourceCallerInsertionCleanupRun_lnfPrefix cleanedMemory secondRemove
  have headerFrame := (addFrame layout.lnf.headers 31 (by simp [sourceLnfStateCells])).1
  have typeFrame := (addFrame layout.lnf.types 32 (by simp [sourceLnfStateCells])).1
  have recovered := sourceLnfTwoFreshNodes_fields addMemory.lnf (headerFrame.trans headerTyped) (typeFrame.trans typeTyped)
    differentNodes headerOne headerTwo typeOne typeTwo headerOrderOne headerOrderTwo typeOrderOne typeOrderTwo
    addOne secondFrame addTwo (sourceLnfStateFrame_trans restored.2.2.2.1 removeFrame) removeOne lastFrame removeTwo
  exact sourceLnfStateFrame_trans addFrame recovered

end LNF.Reducible.DfsD3
