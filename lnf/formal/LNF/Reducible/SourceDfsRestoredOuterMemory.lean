module

public import LNF.Reducible.SourceDfsCaptureRestoreOuterRows
import LNF.Reducible.SourceDfsConstructorHistory

public section

/-! Assemble all seventeen current outer reads with freshly selected native
row cells. Disabled depth has no level field, as derived from the constructor;
enabled depth uses saved level values. No desired AFTER reads occur in source
composition roots. Current payload/storage/frame inputs here are helper data. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def relocatedOuterLayout (layout : SourceLoopLayout N) (children intervals : N → Nat) : SourceLoopLayout N :=
  { layout with children := { layout.children with cell := children }, intervalCell := intervals }

theorem graphSource_afterPayloadFrame {before after : OwnedHeap} {layout : GraphSourceLayout N}
    {root : N} {successors : N → List N}
    (memory : GraphSourceMemory before layout root successors) (frame : GraphPayloadFrame before after) :
    GraphSourceMemory after layout root successors := by
  have dictionary := frame _ _ memory.dictionaryOwned (by simp [GraphPayloadRegion, graphDictionaryRole])
  obtain ⟨entries, order, typed⟩ := memory.dictionaryTyped
  refine ⟨dictionary.2.trans memory.dictionaryOwned, ⟨entries, order, dictionary.1.trans typed⟩, ?_, ?_, ?_, memory.realChildren⟩
  · intro node nonRoot
    simpa only [readSubscript, dictionary.1] using memory.cellRead node nonRoot
  · intro node nonRoot
    exact (frame _ _ (memory.setsOwned node nonRoot) (by simp [GraphPayloadRegion, graphSuccessorRole])).1.trans (memory.sets node nonRoot)
  · intro node nonRoot
    exact (frame _ _ (memory.setsOwned node nonRoot) (by simp [GraphPayloadRegion, graphSuccessorRole])).2.trans (memory.setsOwned node nonRoot)

theorem sourceBackendHistory_disabledLevel {initial constructed before : OwnedHeap} {constructor : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (seed : SourceBackendSeedRun constructor root check depth intervals reverse initial constructed)
    (history : JointBackendHistory constructor.tree constructor.successors intervals reverse constructed before) :
    readAttribute before.heap (.reference constructor.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference constructor.tree) "level" = none := by
  obtain ⟨order, typed⟩ := sourceBackendHistory_attributes seed history
  cases depth <;> simp [readAttribute, typed, constructorAttributes, attributePut]

theorem dfsSnapshotReads_restoredLevelTyped {before after : Heap} {tree children intervals reverse : Nat}
    {data : DfsSnapshotPayload}
    (typed : LevelDictionaryTyped before (.reference tree))
    (old : DfsSnapshotReads before tree children intervals reverse data)
    (current : DfsSnapshotReads after tree children intervals reverse data)
    (treeFrame : after tree = before tree)
    (mode : readAttribute before (.reference tree) "use_depth" = some (.boolean false) →
      readAttribute before (.reference tree) "level" = none) :
    LevelDictionaryTyped after (.reference tree) := by
  intro receiver field
  cases level : data.level with
  | none =>
    have disabled : readAttribute before (.reference tree) "use_depth" = some (.boolean false) := by
      simpa only [level, SnapshotLevelReads] using old.levelData
    have absent := mode disabled
    have oldField : readAttribute before (.reference tree) "level" = some receiver := by
      simpa only [readAttribute, treeFrame] using field
    rw [absent] at oldField
    cases oldField
  | some payload =>
    rcases payload with ⟨values, keys⟩
    have oldLevel : SnapshotLevelReads before tree (some (values, keys)) := by simpa only [level] using old.levelData
    have newLevel : SnapshotLevelReads after tree (some (values, keys)) := by simpa only [level] using current.levelData
    obtain ⟨_, oldAddress, oldField, oldTyped⟩ := oldLevel
    obtain ⟨_, address, currentField, currentTyped⟩ := newLevel
    obtain ⟨owned, entries, order, reference, dictionary, noNil⟩ := typed _ oldField
    have same : oldAddress = owned := Value.reference.inj reference
    rw [← same] at dictionary
    have sameEntries := (Object.dictionary.inj (Option.some.inj (oldTyped.symm.trans dictionary))).1
    have receiverSame : receiver = .reference address := Option.some.inj (field.symm.trans currentField)
    refine ⟨address, values, keys, receiverSame, currentTyped, ?_⟩
    intro key
    simpa only [sameEntries] using noNil key

theorem dfsSnapshotReads_restoredOuterMemory {layout : SourceLoopLayout N} {root source target : N}
    {successors : N → List N} {before after : OwnedHeap} {env : Environment}
    {tree : HybridTree N} {clock : HybridClock N} {data : DfsSnapshotPayload}
    (memory : SourceOuterMemory layout root source target successors before env tree clock)
    (old : DfsSnapshotReads before.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (current : DfsSnapshotReads after.heap layout.children.tree layout.children.dictionary layout.intervals layout.reverse data)
    (treeFrame : after.heap layout.children.tree = before.heap layout.children.tree)
    (core : BackendStorageCore after layout.children.tree layout.children.dictionary layout.intervals layout.reverse)
    (graphFrame : GraphPayloadFrame before after)
    (mode : readAttribute before.heap (.reference layout.children.tree) "use_depth" = some (.boolean false) →
      readAttribute before.heap (.reference layout.children.tree) "level" = none) :
    ∃ childCell intervalCell : N → Nat,
      SourceOuterMemory (relocatedOuterLayout layout childCell intervalCell) root source target successors after env tree clock := by
  obtain ⟨⟨childCell, children⟩, ⟨intervalCell, intervals⟩, parents, reverse⟩ :=
    dfsSnapshotReads_relocatedOuterRows memory old current treeFrame
  let next := relocatedOuterLayout layout childCell intervalCell
  have attributes : ∀ name, readAttribute after.heap (.reference layout.children.tree) name =
      readAttribute before.heap (.reference layout.children.tree) name := by
    intro name
    simp only [readAttribute, treeFrame]
  obtain ⟨parentAddress, parentField, parentTyped⟩ := current.parentsData
  have parentSame : parentAddress = layout.parent := Value.reference.inj (Option.some.inj
    (parentField.symm.trans ((attributes "pred").trans memory.hierarchy.hierarchy.parentField)))
  rw [parentSame] at parentTyped
  have reads : SourceOuterReads next root source target after.heap env tree clock :=
    ⟨(attributes "succ").trans memory.hierarchy.hierarchy.children.fieldRead,
      fun node => (children node).1, fun node => (children node).2,
      (attributes "pred").trans memory.hierarchy.hierarchy.parentField,
      parents, ⟨_, _, parentTyped⟩, memory.hierarchy.consistent, memory.hierarchy.unique,
      memory.hierarchy.rootNil, dfsSnapshotReads_restoredLevelTyped memory.hierarchy.levelTyped old current treeFrame mode,
      fun node => (intervals node).1, fun node => (intervals node).2,
      ⟨_, _, current.reverseData⟩, reverse, (attributes "virtual_root").trans memory.rootRead,
      memory.nilOnlyRoot, ⟨memory.bindings.tree, memory.bindings.graph, memory.bindings.intervals,
        memory.bindings.reverse, memory.bindings.source, memory.bindings.target⟩⟩
  have storage : JointBackendStorage after next.children.tree next.children.dictionary next.intervals next.reverse
      (loopGraphLayout next) root successors :=
    ⟨core.live, core.fields, core.children, core.clock, graphSource_afterPayloadFrame memory.graph graphFrame⟩
  exact ⟨childCell, intervalCell, jointBackendStorage_outerMemory storage reads⟩

end LNF.Reducible.DfsD3
