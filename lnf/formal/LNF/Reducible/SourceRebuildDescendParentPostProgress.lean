module

public import LNF.Reducible.SourceRebuildPrepareParentPostProgress

public section

/-! The guarded fresh-child parent write cannot change the parent of an
already completed row: its interval key would contradict the actual guard. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildGuardedDescend_parentPostProgress {before after : OwnedHeap}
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
    (intervalVisited : SourceRebuildIntervalVisitedKeys before.heap intervals visited)
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (progress : SourceRebuildParentPostProgress before.heap parents intervals)
    (guard : nativeIntSetContains before.heap (.reference visited) child = some false)
    (run : SourceRebuildDescendRun tree children stack node child pre before after) :
    SourceRebuildParentPostProgress after.heap parents intervals := by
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
  intro candidate parent stamp parentRead post
  have oldPost := (sourceRebuildDescend_postAt_iff storage stackOwned rows.successorField shape run).mp post
  have different : candidate ≠ child := by
    intro same
    subst candidate
    obtain ⟨cell,first,read,array⟩ := oldPost
    have impossible := (intervalVisited child _ read).symm.trans guard
    cases impossible
  have oldRead : readSubscript before.heap (.reference parents) (.integer candidate) = some (.integer parent) := by
    simpa only [readSubscript,dictionary,rows.parentTyped,different,ite_false] using parentRead
  rcases progress candidate parent stamp oldRead oldPost with unfinished | completed
  · exact Or.inl (sourceRebuildDescend_preservesUnfinishedPost storage stackOwned rows.successorField run unfinished)
  · obtain ⟨parentStamp,parentPost,strict⟩ := completed
    exact Or.inr ⟨parentStamp,(sourceRebuildDescend_postAt_iff storage stackOwned rows.successorField shape run).mpr parentPost,strict⟩

end LNF.Reducible.DfsD3
