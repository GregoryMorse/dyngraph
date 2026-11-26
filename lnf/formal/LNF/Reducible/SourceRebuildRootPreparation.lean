module

public import LNF.Reducible.SourceRebuildRootEnumeration

public section

/-! Actual fresh virtual-root preparation protects existing arrays by object
    kind and allocates its native cursor. No desired AFTER reads are premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

private theorem visitedInsert_arrayFrame {before after : Heap} {visited address : Nat}
    {value : Value} {values : List Value}
    (typed : before address = some (.array values))
    (run : visitedInsert before (.reference visited) value = some after) :
    after address = before address := by
  obtain ⟨previous,current,visitedTyped,currentTyped,membership⟩ := rebuildVisitedInsert_membership run
  have different : address ≠ visited := by
    intro same
    rw [same,visitedTyped] at typed
    cases typed
  exact visitedInsert_otherSetFrame different run

theorem sourceRebuildEnterClock_arrayContents {before after : OwnedHeap}
    {intervals reverse visited address : Nat} {node time : Int} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    after.heap address = some (.array values) := by
  cases run with
  | enter visit interval reverseWrite =>
    have visitedTyped := (visitedInsert_arrayFrame typed visit).trans typed
    cases interval with
    | store allocate assign =>
      have allocatedTyped := (allocateOwned_existingObjects allocate _ _ visitedTyped).trans visitedTyped
      have assignedTyped := (dictionaryWrite_array_frame allocatedTyped assign).trans allocatedTyped
      exact (dictionaryWrite_array_frame assignedTyped reverseWrite).trans assignedTyped

theorem sourceRebuildRootPre_realCursor {before after : OwnedHeap}
    {graph allsources : Nat} {values : List Value} {pre : Value}
    (typed : before.heap allsources = some (.array values))
    (run : SourceRebuildPreRun graph allsources none 0 before pre after) :
    ∃ address, pre = .reference address ∧
      after.heap address = some (.array [.reference allsources,.integer 0]) ∧
      after.heap allsources = some (.array values) := by
  cases run with
  | native mode source allocate =>
    cases source with
    | root root read =>
      exact ⟨_,rfl,(allocateOwned_new_role allocate).2,
        (allocateOwned_existingObjects allocate _ _ typed).trans typed⟩
    | graphNode notRoot lookup read => exact False.elim (notRoot rfl)
  | sorted mode source keys enumeration allocate => cases mode

theorem sourceRebuildRootPrepare_realCursor {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {time nextTime : Int}
    {prepared : Value} {values : List Value}
    (typed : before.heap allsources = some (.array values))
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited none 0 time .none
      before prepared nextTime after) :
    nextTime = time + 1 ∧ ∃ address, prepared = .reference address ∧
      after.heap address = some (.array [.reference allsources,.integer 0]) ∧
      after.heap allsources = some (.array values) := by
  cases run with
  | fresh pending clock iterator =>
    exact ⟨rfl,sourceRebuildRootPre_realCursor (sourceRebuildEnterClock_arrayContents typed clock) iterator⟩
  | resume initialized => exact False.elim (initialized rfl)

theorem sourceRebuildRootPrepare_nextRealLabel {V : Type u}
    {before preparedHeap : OwnedHeap} {after : Heap}
    {intervals reverse graph allsources visited localIndex : Nat} {time nextTime nativeNode : Int}
    {prepared : Value} {values : List Value} {label : Option V → Int}
    (typed : before.heap allsources = some (.array values))
    (real : ∀ value ∈ values, ∃ node : V, value = .integer (label (some node)))
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none 0 time .none
      before prepared nextTime preparedHeap)
    (next : SourceRebuildNextRun none prepared localIndex preparedHeap.heap (some nativeNode) after) :
    ∃ node : V, label (some node) = nativeNode := by
  obtain ⟨clock,address,receiver,cursor,contents⟩ := sourceRebuildRootPrepare_realCursor typed prepare
  apply sourceRebuildNativeRootNext_realLabel contents real _ next
  simp [receiver,readSubscript,cursor]


theorem sourceRebuildSetup_rootListOwned {before after : OwnedHeap}
    {sources graph allsources stack visited : Nat}
    (live : StorageLive before)
    (run : SourceRebuildSetupRun sources graph allsources stack visited before after) :
    StorageLive after ∧ after.owners allsources = some (.privateStorage 8) := by
  cases run with
  | setup sourceRead graphRead filterList concatenate initialTuple initialStack initialVisited =>
    have live1 := allocateOwned_live live filterList
    have live2 := allocateOwned_live live1 concatenate
    have owner2 := (allocateOwned_new_role concatenate).1
    have owner3 := (allocateOwned_old_frame live2 owner2 initialTuple).2.trans owner2
    have live3 := allocateOwned_live live2 initialTuple
    have owner4 := (allocateOwned_old_frame live3 owner3 initialStack).2.trans owner3
    have live4 := allocateOwned_live live3 initialStack
    exact ⟨allocateOwned_live live4 initialVisited,
      (allocateOwned_old_frame live4 owner4 initialVisited).2.trans owner4⟩

theorem sourceBackendSeed_privateArrayContents {before after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    {intervals reverse address token : Nat} {values : List Value}
    (live : StorageLive before) (owner : before.owners address = some (.privateStorage token))
    (typed : before.heap address = some (.array values))
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    after.heap address = some (.array values) := by
  cases run with
  | seed tree clock =>
    obtain ⟨fields,constructedLive,children,frame⟩ := sourceTreeConstructor_joint live tree
    have constructedTyped := (frame address token owner).1.trans typed
    cases clock with
    | dictionaries interval rev =>
      have intervalTyped := (allocateOwned_existingObjects interval _ _ constructedTyped).trans constructedTyped
      exact (allocateOwned_existingObjects rev _ _ intervalTyped).trans intervalTyped

theorem sourceRebuildSetupSeed_rootPrepareContents {before controls constructed after : OwnedHeap}
    {layout : TreeConstructorLayout} {sources graph allsources stack visited intervals reverse : Nat}
    {sourceValues : List Value} {entries : Int → Option Value} {keys : List Int}
    {prepared : Value} {time nextTime : Int}
    (live : StorageLive before)
    (sourceTyped : before.heap sources = some (.array sourceValues))
    (dictionaryTyped : before.heap graph = some (.dictionary entries keys))
    (setup : SourceRebuildSetupRun sources graph allsources stack visited before controls)
    (seed : SourceBackendSeedRun layout 0 false false intervals reverse controls constructed)
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none 0 time .none
      constructed prepared nextTime after) :
    nextTime = time + 1 ∧ ∃ address, prepared = .reference address ∧
      after.heap address = some (.array [.reference allsources,.integer 0]) ∧
      after.heap allsources = some (.array
        (sourceValues ++ (keys.filter (fun key => !decide (.integer key ∈ sourceValues))).map Value.integer)) := by
  obtain ⟨controlsLive,owner⟩ := sourceRebuildSetup_rootListOwned live setup
  have contents := sourceRebuildSetup_rootListContents sourceTyped dictionaryTyped setup
  exact sourceRebuildRootPrepare_realCursor
    (sourceBackendSeed_privateArrayContents controlsLive owner contents seed) prepare

end LNF.Reducible.DfsD3
