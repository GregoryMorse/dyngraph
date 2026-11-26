module

import LNF.Reducible.SourceDfsNodeTreeData
public import LNF.Reducible.SourceNodeClockAddData
import LNF.Reducible.SourceDfsInitialSnapshotReads

public section

/-! Actual default registration transforms the six native snapshot fields.
Input key-order soundness and clock frontier conditions are explicit ordinary
BEFORE invariants; legal-history production of them is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def registeredDfsSnapshotPayload (data : DfsSnapshotPayload) (node root low ending : Int)
    (rootValues : List Value) : DfsSnapshotPayload where
  children := snapshotListDataSet (snapshotListDataSet data.children node []) root (rootValues ++ [.integer node])
  childOrder := data.childOrder ++ [node]
  parents := fun key => if key = node then some (.integer root) else data.parents key
  parentOrder := data.parentOrder ++ [node]
  roots := data.roots ++ [.integer node]
  level := none
  intervals := snapshotListDataSet (snapshotListDataSet data.intervals node [.integer ending, .integer (ending + 1)]) root [.integer low, .integer (ending + 2)]
  intervalOrder := data.intervalOrder ++ [node]
  reverse := fun key => if key = ending + 2 then some (.integer root) else if key = ending + 1 then some (.integer node) else if key = ending then some (.integer node) else data.reverse key
  reverseOrder := (data.reverseOrder ++ [ending + 1]) ++ [ending + 2]

theorem snapshotRegistration_keyOrder {data : Int → Option (List Value)} {order : List Int}
    {node root : Int} {nodeValues rootValues : List Value}
    (unique : order.Nodup) (domain : ∀ key, data key ≠ none ↔ key ∈ order)
    (absent : data node = none) (rootPresent : data root ≠ none) :
    (order ++ [node]).Nodup ∧
    ∀ key, snapshotListDataSet (snapshotListDataSet data node nodeValues) root rootValues key ≠ none ↔
      key ∈ order ++ [node] := by
  have fresh : node ∉ order := fun member => (domain node).mpr member absent
  have rootMember := (domain root).mp rootPresent
  have appended : (order ++ [node]).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨unique, by simp, ?_⟩
    intro first member second singleton
    have same : second = node := by simpa using singleton
    subst second
    intro equal
    exact fresh (equal ▸ member)
  refine ⟨appended, ?_⟩
  intro key
  by_cases atRoot : key = root
  · subst key
    simp [snapshotListDataSet, rootMember]
  · by_cases atNode : key = node
    · subst key
      simp [snapshotListDataSet, atRoot]
    · simpa [snapshotListDataSet, atRoot, atNode] using domain key

theorem sourceAddNodeDfs_snapshotReads {before after : OwnedHeap}
    {tree children intervals reverse graph childCell intervalCell : Nat}
    {node root low ending : Int} {rootValues : List Value} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer root))
    (disabled : data.level = none)
    (childSound : ∀ key, key ∈ data.childOrder → data.children key ≠ none)
    (intervalSound : ∀ key, key ∈ data.intervalOrder → data.intervals key ≠ none)
    (childAbsent : data.children node = none) (parentAbsent : data.parents node = none)
    (intervalAbsent : data.intervals node = none)
    (childRoot : data.children root = some rootValues)
    (intervalRoot : data.intervals root = some [.integer low, .integer ending])
    (reverseEnd : data.reverse ending = some (.integer root))
    (reverseNext : data.reverse (ending + 1) = none)
    (reverseLast : data.reverse (ending + 2) = none)
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    let updated := registeredDfsSnapshotPayload data node root low ending rootValues
    DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      (∀ key, key ∈ updated.childOrder → updated.children key ≠ none) ∧
      (∀ key, key ∈ updated.intervalOrder → updated.intervals key ≠ none) := by
  obtain ⟨parents, parentRead, parentTyped⟩ := reads.parentsData
  obtain ⟨roots, rootsRead, rootsTyped⟩ := reads.rootsData
  have treeData := sourceAddNodeDfs_treeData storage reads.treeTyped rootRead parentRead rootsRead
    parentTyped rootsTyped reads.childrenData childAbsent parentAbsent childRoot run
  have clockData := sourceAddNodeDfs_clockData storage rootRead reads.intervalData intervalAbsent
    intervalRoot reads.reverseData reverseEnd reverseNext reverseLast run
  have childKeys := snapshotRegistration_keyOrder (root := root) (node := node) reads.childKeysUnique
    (fun key => ⟨reads.childKeysComplete key, childSound key⟩) childAbsent (by simp [childRoot])
    (nodeValues := []) (rootValues := rootValues ++ [.integer node])
  have intervalKeys := snapshotRegistration_keyOrder (root := root) (node := node) reads.intervalKeysUnique
    (fun key => ⟨reads.intervalKeysComplete key, intervalSound key⟩) intervalAbsent (by simp [intervalRoot])
    (nodeValues := [.integer ending, .integer (ending + 1)])
    (rootValues := [.integer low, .integer (ending + 2)])
  have attrFrame : ∀ name, readAttribute after.heap (.reference tree) name = readAttribute before.heap (.reference tree) name := by
    intro name
    simp only [readAttribute, treeData.2.2.2]
  obtain ⟨attrs, order, typed⟩ := reads.treeTyped
  have levelRead : SnapshotLevelReads before.heap tree none := by simpa only [disabled] using reads.levelData
  refine ⟨⟨⟨attrs, order, treeData.2.2.2.trans typed⟩, treeData.1, childKeys.1,
    fun key present => (childKeys.2 key).mp present,
    ⟨parents, (attrFrame "pred").trans parentRead, treeData.2.1⟩,
    ⟨roots, (attrFrame "root_succ").trans rootsRead, treeData.2.2.1⟩,
    (attrFrame "use_depth").trans levelRead,
    clockData.1, intervalKeys.1, fun key present => (intervalKeys.2 key).mp present,
    clockData.2⟩, ?_, ?_⟩
  · exact fun key member => (childKeys.2 key).mpr member
  · exact fun key member => (intervalKeys.2 key).mpr member

end LNF.Reducible.DfsD3
