module

public import LNF.Reducible.SourceTreeEdgeData

public section

/-! Consistency and uniqueness follow for the exact partial edge payloads.
    The executed header supplies the old virtual parent; no AFTER invariant. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem snapshotChildParentConsistency_addEdge
    {children : Int → Option (List Value)} {parents : Int → Option Value}
    {root source target : Int} {rootValues sourceValues : List Value}
    (consistent : SnapshotChildParentConsistency children parents)
    (unique : SnapshotUniqueChildLists children)
    (rootData : children root = some rootValues) (sourceData : children source = some sourceValues)
    (unparented : parents target = some (.integer root)) :
    SnapshotChildParentConsistency
      (snapshotAddEdgeChildren children root source target rootValues sourceValues)
      (snapshotAddEdgeParents parents root source target) := by
  by_cases virtual : source = root
  · simpa only [snapshotAddEdgeChildren,snapshotAddEdgeParents,virtual,ite_true] using consistent
  · have oldTargetOnlyRoot : ∀ row values, children row = some values → .integer target ∈ values → row = root := by
      intro row values actual member
      exact Value.integer.inj (Option.some.inj ((consistent row values actual target member).symm.trans unparented))
    intro row values actual child member
    have actualRow : snapshotListDataSet
        (snapshotListDataSet children root (rootValues.erase (.integer target))) source
        (sourceValues ++ [.integer target]) row = some values := by
      simpa only [snapshotAddEdgeChildren,virtual,ite_false] using actual
    by_cases atSource : row = source
    · subst row
      have same : values = sourceValues ++ [.integer target] := by
        simpa only [snapshotListDataSet,ite_true,Option.some.injEq] using actualRow.symm
      subst values
      rcases List.mem_append.mp member with old | added
      · have different : child ≠ target := by
          intro same; subst child
          exact virtual (oldTargetOnlyRoot source sourceValues sourceData old)
        simpa only [snapshotAddEdgeParents,virtual,different,ite_false] using consistent source sourceValues sourceData child old
      · have same : child = target := Value.integer.inj (by simpa using added)
        simp only [snapshotAddEdgeParents,virtual,same,ite_false,ite_true]
    · by_cases atRoot : row = root
      · subst row
        have same : values = rootValues.erase (.integer target) := by
          simpa only [snapshotListDataSet,atSource,ite_false,ite_true,Option.some.injEq] using actualRow.symm
        subst values
        have details := (unique root rootValues rootData).mem_erase_iff.mp member
        have different : child ≠ target := by intro same; exact details.1 (by simp [same])
        simpa only [snapshotAddEdgeParents,virtual,different,ite_false] using consistent root rootValues rootData child details.2
      · have oldRow : children row = some values := by
          simpa only [snapshotListDataSet,atSource,atRoot,ite_false] using actualRow
        have different : child ≠ target := by
          intro same; subst child
          exact atRoot (oldTargetOnlyRoot row values oldRow member)
        simpa only [snapshotAddEdgeParents,virtual,different,ite_false] using consistent row values oldRow child member

theorem snapshotUniqueChildLists_addEdge
    {children : Int → Option (List Value)} {parents : Int → Option Value}
    {root source target : Int} {rootValues sourceValues : List Value}
    (consistent : SnapshotChildParentConsistency children parents)
    (unique : SnapshotUniqueChildLists children)
    (rootData : children root = some rootValues) (sourceData : children source = some sourceValues)
    (unparented : parents target = some (.integer root)) :
    SnapshotUniqueChildLists (snapshotAddEdgeChildren children root source target rootValues sourceValues) := by
  by_cases virtual : source = root
  · simpa only [snapshotAddEdgeChildren,virtual,ite_true] using unique
  · have absent : .integer target ∉ sourceValues := by
      intro member
      have same : source = root := Value.integer.inj
        (Option.some.inj ((consistent source sourceValues sourceData target member).symm.trans unparented))
      exact virtual same
    intro row values actual
    have actualRow : snapshotListDataSet
        (snapshotListDataSet children root (rootValues.erase (.integer target))) source
        (sourceValues ++ [.integer target]) row = some values := by
      simpa only [snapshotAddEdgeChildren,virtual,ite_false] using actual
    by_cases atSource : row = source
    · subst row
      have same : values = sourceValues ++ [.integer target] := by
        simpa only [snapshotListDataSet,ite_true,Option.some.injEq] using actualRow.symm
      subst values
      exact unique_append_value _ _ (unique source sourceValues sourceData) absent
    · by_cases atRoot : row = root
      · subst row
        have same : values = rootValues.erase (.integer target) := by
          simpa only [snapshotListDataSet,atSource,ite_false,ite_true,Option.some.injEq] using actualRow.symm
        subst values
        exact List.Nodup.erase (.integer target) (unique root rootValues rootData)
      · exact unique row values (by simpa only [snapshotListDataSet,atSource,atRoot,ite_false] using actualRow)

theorem sourceTreeAddEdge_childParentConsistency {before : OwnedHeap} {after : Heap}
    {tree children intervals reverse graph parents roots : Nat} {source target root : Int}
    {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues sourceValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (successorField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsField : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (view : SnapshotDictionaryLists before.heap children childData childOrder)
    (rootData : childData root = some rootValues) (sourceData : childData source = some sourceValues)
    (consistent : SnapshotChildParentConsistency childData parentData)
    (unique : SnapshotUniqueChildLists childData)
    (run : SourceDefaultTreeAddEdgeRun before.heap tree source target root after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after children childAfter childOrder ∧
      after parents = some (.dictionary parentAfter parentOrder) ∧
      SnapshotChildParentConsistency childAfter parentAfter ∧
      SnapshotUniqueChildLists childAfter := by
  obtain ⟨unparented,childrenResult,parentsResult⟩ := sourceTreeAddEdge_data storage successorField parentField
    rootsField parentTyped rootsTyped view rootData sourceData run
  exact ⟨_,_,childrenResult,parentsResult,
    snapshotChildParentConsistency_addEdge consistent unique rootData sourceData unparented,
    snapshotUniqueChildLists_addEdge consistent unique rootData sourceData unparented⟩

end LNF.Reducible.DfsD3
