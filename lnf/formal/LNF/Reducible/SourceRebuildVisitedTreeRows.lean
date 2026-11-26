module

public import LNF.Reducible.SourceRebuildScanTreeRows
import LNF.Reducible.SourceRebuildVisitedEvolution
import LNF.Reducible.SourceRebuildPendingLoop
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Actual visited-set expansion obtains the new row from pending provenance.
Actual native scan preserves real visited rows and establishes pending child rows.
Virtual label zero has no real-node child/parent row requirement. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SourceRebuildVisitedTreeRowDomain (heap : Heap) (tree children visited : Nat) : Prop :=
  ∀ candidate, candidate ≠ 0 → nativeIntSetContains heap (.reference visited) candidate = some true →
    SourceRebuildTreeRowDomain heap tree children candidate

@[expose] def SourceRebuildPendingTreeRowDomain (heap : Heap) (tree children : Nat)
    (rows : List RebuildPendingRow) : Prop :=
  ∀ row ∈ rows, row.2.1 ≠ 0 → SourceRebuildTreeRowDomain heap tree children row.2.1

theorem sourceRebuildPrepare_visitedTreeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set previous))
    (domain : SourceRebuildVisitedTreeRowDomain before.heap tree children visited)
    (nodeDomain : node ≠ 0 → SourceRebuildTreeRowDomain before.heap tree children node)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) :
    SourceRebuildVisitedTreeRowDomain after.heap tree children visited := by
  obtain ⟨current,currentTyped,membership,clockTime⟩ := sourceRebuildPrepare_visitedMembership typed run
  intro candidate real member
  have belongs : .integer candidate ∈ current := by
    simpa [nativeIntSetContains,currentTyped] using member
  rcases (membership _).mp belongs with prior | fresh
  · have oldMember : nativeIntSetContains before.heap (.reference visited) candidate = some true :=
      by simpa [nativeIntSetContains,typed] using prior
    exact sourceRebuildPrepare_treeRowDomain storage (domain candidate real oldMember) run
  · have same : candidate = node := Value.integer.inj fresh.2
    subst candidate
    exact sourceRebuildPrepare_treeRowDomain storage (nodeDomain real) run

theorem sourceRebuildScan_visitedTreeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited index : Nat} {order : Option Nat}
    {node time finalTime : Int} {pre : Value} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set previous))
    (domain : SourceRebuildVisitedTreeRowDomain before.heap tree children visited)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited order node time pre
      index before finalTime after) :
    SourceRebuildVisitedTreeRowDomain after.heap tree children visited := by
  have frame := sourceRebuildScan_visitedFrame run visited previous typed
  intro candidate real member
  have prior : nativeIntSetContains before.heap (.reference visited) candidate = some true :=
    by simpa only [nativeIntSetContains,frame] using member
  exact sourceRebuildScan_treeRowDomain storage (domain candidate real prior) run

theorem sourceRebuildDescend_newTreeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph stack : Nat} {parent child : Int} {pre : Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceRebuildDescendRun tree children stack parent child pre before after) :
    SourceRebuildTreeRowDomain after.heap tree children child := by
  obtain ⟨cell,values,parents,entries,order,childRead,childOwned,childTyped,parentField,parentTyped,parentRead⟩ :=
    sourceRebuildDescend_childParentRows storage run
  let view : ParentDictionaryView after.heap (.reference tree) := ⟨parents,entries,order,parentTyped,parentField⟩
  exact ⟨⟨.reference cell,childRead⟩,⟨view,parent,(parentDictionary_lookup view child).symm.trans parentRead⟩⟩

theorem sourceRebuildScan_pendingTreeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph stack visited cursor localIndex : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (pending : SourceRebuildPendingStack before stack rows)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (domains : SourceRebuildPendingTreeRowDomain before.heap tree children rows)
    (nodeDomain : node ≠ 0 → SourceRebuildTreeRowDomain before.heap tree children node)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after) :
    ∃ finalRows, SourceRebuildPendingStack after stack finalRows ∧
      SourceRebuildPendingTreeRowDomain after.heap tree children finalRows := by
  induction run generalizing rows cursorIndex with
  | skip next guard tail ih =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    exact ih current currentPending cursorOwned currentCursor
      (by simpa only [readAttribute,frame] using childField)
      (fun row member real => sourceRebuildNext_treeRowDomain storage (domains row member real) next)
      (fun real => sourceRebuildNext_treeRowDomain storage (nodeDomain real) next)
  | child next guard descend =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have frame := maintainedHistory_attributeFrame attributeTyped history
    dsimp only at frame
    obtain ⟨parentTuple,childTuple,finalPending⟩ := sourceRebuildPendingStack_descend current currentPending
      (Or.inr ⟨cursor,receiver,_,rfl,cursorOwned,currentCursor⟩)
      (by simpa only [readAttribute,frame] using childField) descend
    refine ⟨_,finalPending,?_⟩
    intro row member real
    simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with prior | rfl | rfl
    · exact sourceRebuildDescend_existingRowDomains current
        (sourceRebuildNext_treeRowDomain storage (domains row prior real) next) descend
    · exact sourceRebuildDescend_existingRowDomains current
        (sourceRebuildNext_treeRowDomain storage (nodeDomain real) next) descend
    · exact sourceRebuildDescend_newTreeRowDomain current descend
  | exhausted next clock =>
    have history := sourceRebuildNext_history (tree := tree) (children := children)
      (intervals := intervals) (reverse := reverse) (graph := graph) next
    have current := maintainedHistory_projection storage history
    have currentPending := sourceRebuildPendingStack_nativeNext pending cursorOwned cursorTyped next
    exact ⟨rows,sourceRebuildPendingStack_exitClock current currentPending clock,
      fun row member real => sourceRebuildExitClock_treeRowDomain current
        (sourceRebuildNext_treeRowDomain storage (domains row member real) next) clock⟩

theorem sourceRebuildWhile_visitedTreeRowDomain {before after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat}
    {time finalTime : Int} {previous : List Value} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (typed : before.heap visited = some (.set previous))
    (visitedDomain : SourceRebuildVisitedTreeRowDomain before.heap tree children visited)
    (pending : SourceRebuildPendingStack before stack rows)
    (pendingDomain : SourceRebuildPendingTreeRowDomain before.heap tree children rows)
    (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (run : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited none
      time before finalTime after) :
    SourceRebuildVisitedTreeRowDomain after.heap tree children visited := by
  induction run generalizing previous rows with
  | done => exact visitedDomain
  | @step start preparedState iteratedState endState poppedHeap tupleValue preValue nextPre size node clock preparedTime nextTime finalTime length notEmpty pop nodeRead preRead prepare scan tail ih =>
    obtain ⟨priorRows,tuple,decomposition,valueEqual,poppedPending,poppedCursor⟩ :=
      sourceRebuildPendingStack_pop pending pop nodeRead preRead
    have mutation := rebuildArrayPop_mutation pop
    have poppedHistory : MaintainedBackendHistory tree children intervals reverse graph _ _ :=
      .array mutation (.done _)
    have poppedStorage := maintainedHistory_projection storage poppedHistory
    have setFrame := arrayMutation_setObjectFrame mutation visited previous typed
    have poppedVisited : SourceRebuildVisitedTreeRowDomain poppedHeap tree children visited := by
      intro candidate real member
      have prior := member
      simp only [nativeIntSetContains,setFrame] at prior
      exact sourceRebuildPop_treeRowDomain storage (visitedDomain candidate real prior) pop
    have nodeDomain := fun real => sourceRebuildPop_treeRowDomain storage
      (pendingDomain (tuple,node,preValue) (by simp [decomposition]) real) pop
    have poppedDomain : SourceRebuildPendingTreeRowDomain poppedHeap tree children priorRows := by
      intro row member real
      exact sourceRebuildPop_treeRowDomain storage (pendingDomain row (by simp [decomposition,member]) real) pop
    have preparedVisited := sourceRebuildPrepare_visitedTreeRowDomain poppedStorage
      (setFrame.trans typed) poppedVisited nodeDomain prepare
    have preparedNode := fun real => sourceRebuildPrepare_treeRowDomain poppedStorage (nodeDomain real) prepare
    have preparedDomains : SourceRebuildPendingTreeRowDomain preparedState.heap tree children priorRows :=
      fun row member real => sourceRebuildPrepare_treeRowDomain poppedStorage (poppedDomain row member real) prepare
    have prepareHistory := sourceRebuildPrepare_history poppedStorage prepare
    have preparedStorage := maintainedHistory_projection poppedStorage prepareHistory
    have preparedPending := sourceRebuildPendingStack_prepare poppedPending prepare
    obtain ⟨current,currentTyped,membership,clockTime⟩ := sourceRebuildPrepare_visitedMembership (setFrame.trans typed) prepare
    obtain ⟨address,receiver,index,equal,cursorOwned,cursorTyped⟩ := sourceRebuildPendingCursor_prepare poppedCursor prepare
    subst_vars
    obtain ⟨attributes,order,attributeTyped⟩ := storage.core.fields.attributes
    have first := maintainedHistory_attributeFrame attributeTyped poppedHistory
    dsimp only at first
    have second := maintainedHistory_attributeFrame (first.trans attributeTyped) prepareHistory
    dsimp only at second
    obtain ⟨iteratedRows,iteratedPending,iteratedDomains⟩ := sourceRebuildScan_pendingTreeRowDomain
      preparedStorage preparedPending cursorOwned cursorTyped
      (by simpa only [readAttribute,second,first] using childField) preparedDomains preparedNode scan
    have iteratedVisited := sourceRebuildScan_visitedTreeRowDomain preparedStorage currentTyped preparedVisited scan
    have scanHistory := sourceRebuildScan_history preparedStorage scan
    have iteratedStorage := maintainedHistory_projection preparedStorage scanHistory
    have third := maintainedHistory_attributeFrame (second.trans (first.trans attributeTyped)) scanHistory
    exact ih iteratedStorage ((sourceRebuildScan_visitedFrame scan visited current currentTyped).trans currentTyped)
      iteratedVisited iteratedPending iteratedDomains
      (by simpa only [readAttribute,third,second,first] using childField)

end LNF.Reducible.DfsD3
