module

public import LNF.Reducible.SourceTreeNodeAddData
import LNF.Reducible.SourceDfsReparentConsistency

public section

/-! Partial native child/parent rows: actual fresh-node construction preserves
    consistency and duplicate-free lists. Missing rows remain explicit; executed
    loop freshness and whole Jungle correspondence are separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def SnapshotChildParentConsistency (children : Int → Option (List Value))
    (parents : Int → Option Value) : Prop :=
  ∀ source values, children source = some values →
    ∀ target, .integer target ∈ values → parents target = some (.integer source)

@[expose] def SnapshotUniqueChildLists (children : Int → Option (List Value)) : Prop :=
  ∀ source values, children source = some values → values.Nodup

theorem snapshotChildParentConsistency_freshNode
    {children : Int → Option (List Value)} {parents : Int → Option Value}
    {node root : Int} {rootValues : List Value}
    (consistent : SnapshotChildParentConsistency children parents)
    (parentAbsent : parents node = none) (childAbsent : children node = none)
    (rootData : children root = some rootValues) :
    SnapshotChildParentConsistency
      (snapshotListDataSet (snapshotListDataSet children node []) root (rootValues ++ [.integer node]))
      (fun current => if current = node then some (.integer root) else parents current) := by
  have nodeDifferent : node ≠ root := by
    intro same; rw [same,rootData] at childAbsent; cases childAbsent
  have oldAbsent : ∀ source values, children source = some values → .integer node ∉ values := by
    intro source values row member
    have impossible := consistent source values row node member
    rw [parentAbsent] at impossible
    cases impossible
  intro source values row target member
  by_cases atRoot : source = root
  · subst source
    have valuesSame : values = rootValues ++ [.integer node] := by
      simpa only [snapshotListDataSet,ite_true,Option.some.injEq] using row.symm
    subst values
    rcases List.mem_append.mp member with old | added
    · have different : target ≠ node := by
        intro same; subst target; exact oldAbsent root rootValues rootData old
      simpa only [different,ite_false] using consistent root rootValues rootData target old
    · have same : target = node := Value.integer.inj (by simpa using added)
      simp only [same,ite_true]
  · by_cases atNode : source = node
    · subst source
      have empty : values = [] := by
        simpa only [snapshotListDataSet,atRoot,ite_false,ite_true,Option.some.injEq] using row.symm
      subst values
      cases member
    · have oldRow : children source = some values := by
        simpa only [snapshotListDataSet,atRoot,atNode,ite_false] using row
      have different : target ≠ node := by
        intro same; subst target; exact oldAbsent source values oldRow member
      simpa only [different,ite_false] using consistent source values oldRow target member

theorem snapshotUniqueChildLists_freshNode
    {children : Int → Option (List Value)} {parents : Int → Option Value}
    {node root : Int} {rootValues : List Value}
    (consistent : SnapshotChildParentConsistency children parents)
    (unique : SnapshotUniqueChildLists children)
    (parentAbsent : parents node = none) (childAbsent : children node = none)
    (rootData : children root = some rootValues) :
    SnapshotUniqueChildLists
      (snapshotListDataSet (snapshotListDataSet children node []) root (rootValues ++ [.integer node])) := by
  have absent : .integer node ∉ rootValues := by
    intro member
    have impossible := consistent root rootValues rootData node member
    rw [parentAbsent] at impossible
    cases impossible
  intro source values row
  by_cases atRoot : source = root
  · subst source
    have same : values = rootValues ++ [.integer node] := by
      simpa only [snapshotListDataSet,ite_true,Option.some.injEq] using row.symm
    subst values
    exact unique_append_value _ _ (unique root rootValues rootData) absent
  · by_cases atNode : source = node
    · subst source
      have empty : values = [] := by
        simpa only [snapshotListDataSet,atRoot,ite_false,ite_true,Option.some.injEq] using row.symm
      subst values
      simp
    · exact unique source values (by simpa only [snapshotListDataSet,atRoot,atNode,ite_false] using row)

theorem sourceTreeAddNode_childParentConsistency {before after : OwnedHeap} {tree children intervals reverse graph cell parents roots : Nat}
    {node root : Int} {childData : Int → Option (List Value)} {parentData : Int → Option Value}
    {childOrder parentOrder : List Int} {rootValues rootsValues : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (treeTyped : ∃ entries order, before.heap tree = some (.attributes entries order))
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (parentRead : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (rootsRead : readAttribute before.heap (.reference tree) "root_succ" = some (.reference roots))
    (parentTyped : before.heap parents = some (.dictionary parentData parentOrder))
    (rootsTyped : before.heap roots = some (.array rootsValues))
    (childrenView : SnapshotDictionaryLists before.heap children childData childOrder)
    (childAbsent : childData node = none) (parentAbsent : parentData node = none)
    (rootData : childData root = some rootValues)
    (consistent : SnapshotChildParentConsistency childData parentData)
    (unique : SnapshotUniqueChildLists childData)
    (run : SourceDefaultTreeAddNodeRun tree children node cell before after) :
    ∃ childAfter : Int → Option (List Value), ∃ parentAfter : Int → Option Value,
      SnapshotDictionaryLists after.heap children childAfter (childOrder ++ [node]) ∧
      after.heap parents = some (.dictionary parentAfter (parentOrder ++ [node])) ∧
      SnapshotChildParentConsistency childAfter parentAfter ∧
      SnapshotUniqueChildLists childAfter := by
  obtain ⟨childrenResult,parentsResult,_,_⟩ := sourceTreeAddNode_data storage treeTyped rootRead parentRead
    rootsRead parentTyped rootsTyped childrenView childAbsent parentAbsent rootData run
  exact ⟨_,_,childrenResult,parentsResult,
    snapshotChildParentConsistency_freshNode consistent parentAbsent childAbsent rootData,
    snapshotUniqueChildLists_freshNode consistent unique parentAbsent childAbsent rootData⟩

end LNF.Reducible.DfsD3
