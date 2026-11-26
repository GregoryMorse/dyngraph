module

public import LNF.Reducible.SourceRebuildPendingParentChain
public import LNF.Reducible.SourceRebuildPendingKeyRows

public section
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

/-! Only the fresh child's parent slot changes. Initialized suspended labels
are visited, hence differ from the unvisited child selected by the actual guard. -/
theorem sourceRebuildPendingParentChainFrom_rowFrames {heap after : Heap} {parents : Nat}
    {parent : Value} {rows : List RebuildPendingRow}
    (chain : SourceRebuildPendingParentChainFrom heap parents parent rows)
    (frame : ∀ row ∈ rows, readSubscript after (.reference parents) (.integer row.2.1) =
      readSubscript heap (.reference parents) (.integer row.2.1)) :
    SourceRebuildPendingParentChainFrom after parents parent rows := by
  induction rows generalizing parent with
  | nil => trivial
  | cons head rest ih =>
    refine ⟨(frame head (by simp)).trans chain.1,ih chain.2 ?_⟩
    intro row member
    exact frame row (by simp [member])

theorem sourceRebuildGuardedDescend_pendingParentChain {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack visited cursor : Nat}
    {root node child cursorIndex : Int} {receiver : Value} {previous : List Value}
    {pendingRows : List RebuildPendingRow} {childData : Int → Option (List Value)}
    {parentData : Int → Option Value} {childOrder parentOrder : List Int}
    {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (pending : SourceRebuildPendingStack before stack pendingRows)
    (chain : SourceRebuildPendingParentChain before.heap parents pendingRows)
    (activeParent : readSubscript before.heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none pendingRows))
    (initialized : SourceRebuildInitializedKeyRows pendingRows previous)
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (visitedTyped : before.heap visited = some (.set previous))
    (rootVisited : .integer root ∈ previous) (nodeVisited : .integer node ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (guard : nativeIntSetContains before.heap (.reference visited) child = some false)
    (run : SourceRebuildDescendRun tree children stack node child (.reference cursor) before after) :
    ∃ parentTuple childTuple,
      SourceRebuildPendingStack after stack
        (pendingRows ++ [(parentTuple,node,.reference cursor),(childTuple,child,.none)]) ∧
      SourceRebuildPendingParentChain after.heap parents
        (pendingRows ++ [(parentTuple,node,.reference cursor),(childTuple,child,.none)]) ∧
      readSubscript after.heap (.reference parents) (.integer child) = some (.integer node) := by
  have fresh : .integer child ∉ previous := by
    simpa only [nativeIntSetContains,visitedTyped,Option.some.injEq,decide_eq_false_iff_not] using guard
  have differentRoot : child ≠ root := by
    intro same
    exact fresh (by simpa only [same] using rootVisited)
  have childAbsent := (keys child).mpr ⟨differentRoot,fresh,by simp⟩
  have parentAbsent := (sameKeys child).mp childAbsent
  have dictionary := sourceRebuildDescend_parentDictionary storage rows.treeTyped rows.rootRead rows.successorField
    rows.parentField rows.rootsField rows.parentTyped rows.rootsTyped rows.view rows.rootData rows.sourceData
    childAbsent parentAbsent pending.owned run
  have oldReadFrame : ∀ candidate, candidate ≠ child →
      readSubscript after.heap (.reference parents) (.integer candidate) =
      readSubscript before.heap (.reference parents) (.integer candidate) := by
    intro candidate different
    simp only [readSubscript,dictionary,rows.parentTyped,different,ite_false]
  have afterChain : SourceRebuildPendingParentChain after.heap parents pendingRows := by
    apply sourceRebuildPendingParentChainFrom_rowFrames chain
    intro row member
    apply oldReadFrame row.2.1
    intro same
    exact fresh (by simpa only [same] using (initialized row member).2)
  have differentNode : node ≠ child := by
    intro same
    exact fresh (by simpa only [same] using nodeVisited)
  have afterActive := (oldReadFrame node differentNode).trans activeParent
  have afterChild : readSubscript after.heap (.reference parents) (.integer child) = some (.integer node) := by
    simp [readSubscript,dictionary]
  obtain ⟨parentTuple,childTuple,afterPending⟩ := sourceRebuildPendingStack_descend storage pending
    (Or.inr ⟨cursor,receiver,cursorIndex,rfl,cursorOwned,cursorTyped⟩) rows.successorField run
  exact ⟨parentTuple,childTuple,afterPending,
    sourceRebuildPendingParentChain_pushFresh afterChain afterActive afterChild,afterChild⟩

end LNF.Reducible.DfsD3
