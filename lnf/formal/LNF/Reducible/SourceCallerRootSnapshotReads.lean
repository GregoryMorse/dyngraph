module

import LNF.Reducible.SourceCallerRootClockData
public import LNF.Reducible.SourceDfsRegistrationSnapshotHistory
import LNF.Reducible.SourceCallerDfsTuple
import LNF.Reducible.SourceCallerRootRegistrationData

public section

/-! Six native fields and legal row/frontier invariants from actual
init_dfs_with_root before caller graph allocation. No AFTER read certificates. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerAddNodeDfs_snapshotReads {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node root low ending : Int} {rootValues : List Value} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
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
  have treeData := sourceCallerAddNodeDfs_treeData storage reads.treeTyped rootRead parentRead rootsRead
    parentTyped rootsTyped reads.childrenData childAbsent parentAbsent childRoot run
  have clockData := sourceCallerAddNodeDfs_clockData storage rootRead reads.intervalData intervalAbsent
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

theorem sourceCallerAddNodeDfs_registrationSnapshotState {before after : OwnedHeap}
    {tree children intervals reverse childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : BackendStorageCore before tree children intervals reverse)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (nonzero : node ≠ 0) (fresh : node ∉ vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated (node :: vertices) := by
  have childAbsent : data.children node = none := by
    by_cases absent : data.children node = none
    · exact absent
    · exact False.elim (((invariant.childDomain node).mp absent).elim nonzero fresh)
  have parentAbsent : data.parents node = none := by
    by_cases absent : data.parents node = none
    · exact absent
    · exact False.elim (((invariant.parentDomain node).mp absent).elim nonzero fresh)
  have intervalAbsent : data.intervals node = none := by
    by_cases absent : data.intervals node = none
    · exact absent
    · exact False.elim (((invariant.intervalDomain node).mp absent).elim nonzero fresh)
  obtain ⟨rootValues, ending, childRoot, intervalRoot, reverseEnd, reverseAbove⟩ := invariant.frontier
  have step := sourceCallerAddNodeDfs_snapshotReads storage reads rootRead invariant.levelNone
    invariant.childSound invariant.intervalSound childAbsent parentAbsent intervalAbsent childRoot intervalRoot
    reverseEnd (reverseAbove (ending + 1) (by omega)) (reverseAbove (ending + 2) (by omega)) run
  refine ⟨registeredDfsSnapshotPayload data node 0 1 ending rootValues, step.1,
    ⟨rfl, step.2.1, step.2.2, ?_, ?_, ?_, ?_⟩⟩
  · intro key
    by_cases zero : key = 0
    · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero]
    · by_cases same : key = node
      · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero]
      · simpa [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero] using invariant.childDomain key
  · intro key
    by_cases same : key = node
    · simp [registeredDfsSnapshotPayload, same]
    · simpa [registeredDfsSnapshotPayload, same] using invariant.parentDomain key
  · intro key
    by_cases zero : key = 0
    · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero]
    · by_cases same : key = node
      · simp [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero]
      · simpa [registeredDfsSnapshotPayload, snapshotListDataSet, zero, same, nonzero] using invariant.intervalDomain key
  · refine ⟨rootValues ++ [.integer node], ending + 2, ?_, ?_, ?_, ?_⟩
    · simp [registeredDfsSnapshotPayload, snapshotListDataSet]
    · simp [registeredDfsSnapshotPayload, snapshotListDataSet]
    · simp [registeredDfsSnapshotPayload]
    · intro key greater
      have last : key ≠ ending + 2 := by omega
      have next : key ≠ ending + 1 := by omega
      have old : key ≠ ending := by omega
      simp [registeredDfsSnapshotPayload, last, next, old, reverseAbove key (by omega)]



theorem dfsSnapshotReads_existingObjects {heap after : Heap}
    {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads heap tree children intervals reverse data)
    (frame : ExistingObjectFrame heap after) :
    DfsSnapshotReads after tree children intervals reverse data := by
  obtain ⟨attrs,order,typed⟩ := reads.treeTyped
  obtain ⟨parents,parentRead,parentTyped⟩ := reads.parentsData
  obtain ⟨roots,rootRead,rootTyped⟩ := reads.rootsData
  exact ⟨⟨attrs,order,(frame _ _ typed).trans typed⟩,
    snapshotDictionaryLists_existingFrame reads.childrenData frame,
    reads.childKeysUnique, reads.childKeysComplete,
    ⟨parents,(existingObjects_attribute frame typed "pred").trans parentRead,
      (frame _ _ parentTyped).trans parentTyped⟩,
    ⟨roots,(existingObjects_attribute frame typed "root_succ").trans rootRead,
      (frame _ _ rootTyped).trans rootTyped⟩,
    snapshotLevelReads_frame typed reads.levelData frame,
    snapshotDictionaryLists_existingFrame reads.intervalData frame,
    reads.intervalKeysUnique, reads.intervalKeysComplete,
    (frame _ _ reads.reverseData).trans reads.reverseData⟩

theorem sourceCallerInitDfsTupleRun_snapshotReads {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat}
    (run : SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before after) :
    DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse initialDfsSnapshotPayload ∧
      readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer 0) := by
  cases run with
  | initializeRun seed returnTuple =>
    have frame := allocateOwned_existingObjects returnTuple
    obtain ⟨order,typed⟩ := sourceInitDfs_attributes seed
    refine ⟨dfsSnapshotReads_existingObjects (sourceInitDfs_snapshotReads seed) frame, ?_⟩
    rw [existingObjects_attribute frame typed]
    simp [readAttribute,typed,constructorAttributes,attributePut]

theorem sourceCallerInitDfsRootRun_snapshotReads {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before) (nonzero : root ≠ 0)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) :
    ∃ data, DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data [root] := by
  cases run with
  | root seed operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live seed).1
    have initial := sourceCallerInitDfsTupleRun_snapshotReads seed
    exact sourceCallerAddNodeDfs_registrationSnapshotState core initial.1
      initialDfsSnapshot_registrationInvariant nonzero (by simp) initial.2 addRoot

end LNF.Reducible.DfsD3
