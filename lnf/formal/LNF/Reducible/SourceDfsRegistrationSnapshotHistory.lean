module

public import LNF.Reducible.SourceDfsRegistrationSnapshotStep
public import LNF.Reducible.SourceDfsRegistrationDomains
import LNF.Reducible.SourceDfsMaintainedInit
public import LNF.Reducible.SourceDfsInitialSnapshotReads

public section

/-! The six native fields through actual fresh, nonzero default registrations.
All per-step reads/frontiers are derived. This is constructor/registration
support for fixed-vertex caller entries, not a claim about arbitrary node APIs. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure DfsRegistrationSnapshotInvariant (data : DfsSnapshotPayload) (vertices : List Int) : Prop where
  levelNone : data.level = none
  childSound : ∀ key, key ∈ data.childOrder → data.children key ≠ none
  intervalSound : ∀ key, key ∈ data.intervalOrder → data.intervals key ≠ none
  childDomain : ∀ key, data.children key ≠ none ↔ key = 0 ∨ key ∈ vertices
  parentDomain : ∀ key, data.parents key ≠ none ↔ key = 0 ∨ key ∈ vertices
  intervalDomain : ∀ key, data.intervals key ≠ none ↔ key = 0 ∨ key ∈ vertices
  frontier : ∃ rootValues ending,
    data.children 0 = some rootValues ∧
    data.intervals 0 = some [.integer 1, .integer ending] ∧
    data.reverse ending = some (.integer 0) ∧
    ∀ key, ending < key → data.reverse key = none

theorem initialDfsSnapshot_registrationInvariant :
    DfsRegistrationSnapshotInvariant initialDfsSnapshotPayload [] := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ⟨[], 2, rfl, rfl, ?_, ?_⟩⟩
  · intro key member
    have same : key = 0 := by simpa [initialDfsSnapshotPayload] using member
    simp [initialDfsSnapshotPayload, same]
  · intro key member
    have same : key = 0 := by simpa [initialDfsSnapshotPayload] using member
    simp [initialDfsSnapshotPayload, same]
  · intro key; simp [initialDfsSnapshotPayload]
  · intro key; simp [initialDfsSnapshotPayload]
  · intro key; simp [initialDfsSnapshotPayload]
  · simp [initialDfsSnapshotPayload, initReverseEntries]
  · intro key greater
    have one : key ≠ 1 := by omega
    have two : key ≠ 2 := by omega
    simp [initialDfsSnapshotPayload, initReverseEntries, one, two]

theorem sourceAddNodeDfs_registrationSnapshotState {before after : OwnedHeap}
    {tree children intervals reverse graph childCell intervalCell : Nat}
    {node : Int} {vertices : List Int} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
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
  have step := sourceAddNodeDfs_snapshotReads storage reads rootRead invariant.levelNone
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

theorem sourceDfsRegistrationHistory_vertexSuffix {before after : OwnedHeap}
    {tree children intervals reverse : Nat} {vertices final : List Int}
    (history : SourceDfsRegistrationHistory tree children intervals reverse before vertices after final) :
    ∃ added, final = added ++ vertices := by
  induction history with
  | done => exact ⟨[], rfl⟩
  | add call tail ih =>
    obtain ⟨added, equal⟩ := ih
    exact ⟨added ++ [_], by simpa [List.append_assoc] using equal⟩

theorem sourceDfsRegistrationHistory_snapshotReads {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {vertices final : List Int} {data : DfsSnapshotPayload}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (invariant : DfsRegistrationSnapshotInvariant data vertices)
    (rootRead : readAttribute before.heap (.reference tree) "virtual_root" = some (.integer 0))
    (history : SourceDfsRegistrationHistory tree children intervals reverse before vertices after final)
    (distinct : final.Nodup) (nonzero : 0 ∉ final) :
    ∃ updated, DfsSnapshotReads after.heap tree children intervals reverse updated ∧
      DfsRegistrationSnapshotInvariant updated final := by
  induction history generalizing data with
  | done => exact ⟨data, reads, invariant⟩
  | @add before middle after vertices final node childCell intervalCell call tail ih =>
    obtain ⟨added, equal⟩ := sourceDfsRegistrationHistory_vertexSuffix tail
    have suffixDistinct : (node :: vertices).Nodup := (List.nodup_append.mp (equal ▸ distinct)).2.1
    have fresh : node ∉ vertices := (List.nodup_cons.mp suffixDistinct).1
    have nodeNonzero : node ≠ 0 := by
      intro same
      apply nonzero
      rw [equal]
      simp [same]
    obtain ⟨updated, nextReads, nextInvariant⟩ := sourceAddNodeDfs_registrationSnapshotState
      storage reads invariant nodeNonzero fresh rootRead call
    obtain ⟨attrs, order, typed⟩ := reads.treeTyped
    have treeFrame := sourceAddNodeDfs_attributeFrame storage typed call
    have nextRoot : readAttribute middle.heap (.reference tree) "virtual_root" = some (.integer 0) := by
      simpa only [readAttribute, treeFrame] using rootRead
    exact ih (sourceAddNodeDfs_maintained storage call) nextReads nextInvariant nextRoot distinct nonzero

theorem sourceInitDfs_registrationSnapshotReads {heap : Heap} {constructed after : OwnedHeap}
    {layout : TreeConstructorLayout} {graph cell intervals reverse : Nat} {vertices : List Int}
    (native : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (history : SourceDfsRegistrationHistory layout.tree layout.successors intervals reverse constructed [] after vertices)
    (distinct : vertices.Nodup) (nonzero : 0 ∉ vertices) :
    ∃ data, DfsSnapshotReads after.heap layout.tree layout.successors intervals reverse data ∧
      DfsRegistrationSnapshotInvariant data vertices := by
  have rootRead : readAttribute constructed.heap (.reference layout.tree) "virtual_root" = some (.integer 0) := by
    obtain ⟨order, typed⟩ := sourceInitDfs_attributes seed
    simp [readAttribute, typed, constructorAttributes, attributePut]
  exact sourceDfsRegistrationHistory_snapshotReads (sourceInitDfs_maintained native seed)
    (sourceInitDfs_snapshotReads seed) initialDfsSnapshot_registrationInvariant rootRead history distinct nonzero

end LNF.Reducible.DfsD3
