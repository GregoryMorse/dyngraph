module

public import LNF.Reducible.SourceRebuildIntervalAncestryFrames

public section

set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

theorem sourceRebuildPrepare_intervalAncestry {before after : OwnedHeap}
    {tree children intervals reverse graph parents allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {pre prepared : Value}
    {parentData : Int → Option Value} {parentOrder : List Int} {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (chain : SourceRebuildPendingParentChain before.heap parents rows)
    (activeParent : readSubscript before.heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none rows))
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate)
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time pre
      before prepared nextTime after) : SourceIntervalAncestry after.heap parents intervals := by
  cases run with
  | fresh pending clock iterator =>
    have entered := sourceRebuildEnterClock_intervalAncestry storage parentField visitedOwned shape ancestry chain activeParent coverage clock
    have current := maintainedHistory_projection storage (sourceRebuildEnterClock_history storage clock)
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
    have treeFrame := sourceRebuildEnterClock_ownedTreeFrame storage visitedOwned clock
    have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
    cases iterator with
    | native mode source allocate =>
      exact sourceRebuildAllocation_intervalAncestry current (parentFrame.trans parentTyped) entered allocate
    | sorted mode source keys enumeration allocate =>
      exact sourceRebuildAllocation_intervalAncestry current (parentFrame.trans parentTyped) entered allocate
  | resume ready => exact ancestry

theorem sourceRebuildGuardedDescend_intervalAncestry {before after : OwnedHeap}
    {tree children intervals reverse graph parents roots stack visited : Nat}
    {root node child time : Int} {pre : Value} {previous : List Value}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues nodeValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (rows : SourceRebuildRowContents before tree children parents roots root node childData parentData
      childOrder parentOrder rootValues nodeValues rootsValues)
    (sameKeys : SnapshotSameChildParentKeys childData parentData)
    (stackOwned : before.owners stack = some privateStackRole)
    (visitedTyped : before.heap visited = some (.set previous))
    (rootVisited : .integer root ∈ previous)
    (keys : SourceRebuildConstructedKeys childData root previous none)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (ancestry : SourceIntervalAncestry before.heap parents intervals)
    (guard : nativeIntSetContains before.heap (.reference visited) child = some false)
    (run : SourceRebuildDescendRun tree children stack node child pre before after) :
    SourceIntervalAncestry after.heap parents intervals := by
  have fresh : .integer child ∉ previous := by
    simpa only [nativeIntSetContains,visitedTyped,Option.some.injEq,decide_eq_false_iff_not] using guard
  have differentRoot : child ≠ root := by
    intro same
    exact fresh (by simpa only [same] using rootVisited)
  have childAbsent := (keys child).mpr ⟨differentRoot,fresh,by simp⟩
  have parentAbsent := (sameKeys child).mp childAbsent
  have dictionary := sourceRebuildDescend_parentDictionary storage rows.treeTyped rows.rootRead rows.successorField
    rows.parentField rows.rootsField rows.parentTyped rows.rootsTyped rows.view rows.rootData rows.sourceData
    childAbsent parentAbsent stackOwned run
  have edges : ∀ a b, sourceRebuildParentReadEdge before.heap parents a b →
      sourceRebuildParentReadEdge after.heap parents a b := by
    intro a b edge
    by_cases same : b = child
    · subst b
      simp only [sourceRebuildParentReadEdge,readSubscript,rows.parentTyped,parentAbsent] at edge
      cases edge
    · simpa only [sourceRebuildParentReadEdge,readSubscript,dictionary,rows.parentTyped,same,ite_false] using edge
  exact sourceIntervalAncestry_ofFrames ancestry edges
    (fun _ _ => (sourceRebuildDescend_entryAt_iff storage stackOwned rows.successorField shape run).mp)
    (fun _ _ => (sourceRebuildDescend_postAt_iff storage stackOwned rows.successorField shape run).mpr)

end LNF.Reducible.DfsD3
