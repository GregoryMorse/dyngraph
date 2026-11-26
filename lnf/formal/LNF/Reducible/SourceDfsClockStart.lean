module

public import LNF.Reducible.SourceDfsClockMemory

public section

/-! Literal ci RHS reads/fresh allocation and the later ts=ci[0] read. Tree
    calls occur between those two statements, on the SAME heap. The seed time
    and window are outputs of source reads, not selected correct results. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def seededHybridClock (clock : HybridClock N) (source target : N) : HybridClock N :=
  { clock with time := clock.post source, windowLow := clock.post source, windowHigh := clock.post target }

theorem clockEvent_seed {state : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory state layout clock) (source target : N) :
    ClockEventMemory state layout (seededHybridClock clock source target) :=
  ⟨memory.storage, memory.cellRead, memory.cells, memory.reverseTyped, memory.reverseRead⟩

inductive ClockWindowBuildRun (before : OwnedHeap) (env : Environment) (layout : ClockLayout N)
    (source target : N) (address : Nat) : OwnedHeap → Environment → Prop where
  | build {intervals sourcePost targetPost : Value} {after : OwnedHeap}
      (referenceRead : env "dfs_int" = some intervals)
      (sourceRead : intervalSlotRead before.heap intervals (layout.label source) 1 = some sourcePost)
      (targetRead : intervalSlotRead before.heap intervals (layout.label target) 1 = some targetPost)
      (allocate : allocateOwned before address privateWindowRole (.array [sourcePost, targetPost]) = some after) :
      ClockWindowBuildRun before env layout source target address after (bindEnvironment env "ci" (.reference address))

theorem clockWindowBuild_projection {before after : OwnedHeap} {env next : Environment} {layout : ClockLayout N}
    {clock : HybridClock N} {source target : N} {address : Nat} (live : StorageLive before)
    (events : ClockEventMemory before layout clock)
    (intervals : env "dfs_int" = some (.reference layout.intervals))
    (reverse : env "dfs_revint" = some (.reference layout.reverse))
    (run : ClockWindowBuildRun before env layout source target address after next) :
    StorageLive after ∧ ClockEventMemory after layout (seededHybridClock clock source target) ∧
      ClockWindowMemory after address (seededHybridClock clock source target) ∧
      next "dfs_int" = some (.reference layout.intervals) ∧ next "dfs_revint" = some (.reference layout.reverse) ∧
      next "ci" = some (.reference address) ∧ PrivateStorageFrame before after := by
  cases run with
  | build referenceRead sourceRead targetRead allocate =>
    have referenceEqual := Option.some.inj (referenceRead.symm.trans intervals)
    rw [referenceEqual] at sourceRead targetRead
    have sourceEqual := Option.some.inj (sourceRead.symm.trans (clockEvent_slotRead events source).2)
    have targetEqual := Option.some.inj (targetRead.symm.trans (clockEvent_slotRead events target).2)
    rw [sourceEqual, targetEqual] at allocate
    obtain ⟨owned, heap⟩ := allocateOwned_new_role allocate
    exact ⟨allocateOwned_live live allocate, clockEvent_seed (clockEvent_afterAllocation live events allocate) source target,
      ⟨owned, heap⟩, by simpa [bindEnvironment] using intervals,
      by simpa [bindEnvironment] using reverse, by simp [bindEnvironment], privateStorageFrame_allocation live allocate⟩

@[expose] def timeFromWindow (heap : Heap) (env : Environment) : Option Environment := do
  let window ← env "ci"
  let value ← readSubscript heap window (.integer 0)
  pure (bindEnvironment env "ts" value)

theorem timeFromWindow_projection {state : OwnedHeap} {env next : Environment} {layout : ClockLayout N}
    {clock : HybridClock N} {source target : N} {address : Nat}
    (events : ClockEventMemory state layout (seededHybridClock clock source target))
    (window : ClockWindowMemory state address (seededHybridClock clock source target))
    (intervals : env "dfs_int" = some (.reference layout.intervals))
    (reverse : env "dfs_revint" = some (.reference layout.reverse)) (ci : env "ci" = some (.reference address))
    (run : timeFromWindow state.heap env = some next) :
    SourceClockMemory state next layout address (seededHybridClock clock source target) := by
  have low := (clockWindow_slotReads window).1
  have nextEqual : next = bindEnvironment env "ts" (.integer (clock.post source)) := by
    simpa [timeFromWindow, ci, low, seededHybridClock] using run.symm
  rw [nextEqual]
  exact ⟨events, window, ⟨by simpa [bindEnvironment] using intervals,
    by simpa [bindEnvironment] using reverse, by simpa [bindEnvironment] using ci, by simp [bindEnvironment, seededHybridClock]⟩⟩

theorem fieldOwner_afterAllocation {before after : OwnedHeap} {treeAddress address : Nat} {name : String}
    {role allocatedRole : StorageRole} {object : Object} (live : StorageLive before)
    (treeOwned : before.owners treeAddress = some .treeAttributes)
    (owner : FieldStorageOwner before.owners before.heap (.reference treeAddress) name role)
    (run : allocateOwned before address allocatedRole object = some after) :
    FieldStorageOwner after.owners after.heap (.reference treeAddress) name role := by
  have treeFrame := allocateOwned_old_frame live treeOwned run
  intro receiver read
  have oldRead : readAttribute before.heap (.reference treeAddress) name = some receiver :=
    by simpa only [readAttribute, treeFrame.1] using read
  obtain ⟨location, equal, owned⟩ := owner receiver oldRead
  exact ⟨location, equal, (allocateOwned_old_frame live owned run).2.trans owned⟩

theorem clockStart_actualReparent [DecidableEq N] {state : OwnedHeap} {after : Heap} {middle : Heap} {env next : Environment}
    {layout : ClockLayout N} {clock : HybridClock N} {source target root oldParent : N} {address : Nat}
    {children : ChildLayout N} {childValues : N → List Value}
    (events : ClockEventMemory state layout (seededHybridClock clock source target))
    (window : ClockWindowMemory state address (seededHybridClock clock source target))
    (intervals : env "dfs_int" = some (.reference layout.intervals))
    (reverse : env "dfs_revint" = some (.reference layout.reverse)) (ci : env "ci" = some (.reference address))
    (childMemory : ChildMemory state.owners state.heap children childValues)
    (rootOwner : FieldStorageOwner state.owners state.heap (.reference children.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner state.owners state.heap (.reference children.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner state.owners state.heap (.reference children.tree) "level" .levelDictionary)
    (remove : TreeRemoveWriteRun state.heap (.reference children.tree) (children.label oldParent)
      (children.label target) (children.label root) middle)
    (add : TreeAddWriteRun middle (.reference children.tree) (children.label source) (children.label target)
      (children.label root) after)
    (time : timeFromWindow after env = some next) :
    SourceClockMemory ⟨after, state.owners⟩ next layout address (seededHybridClock clock source target) := by
  have frame := initialReparent_clockFrame childMemory root oldParent source target rootOwner parentOwner levelOwner remove add
  exact timeFromWindow_projection (clockEvent_afterTreeFrame events frame) (clockWindow_afterTreeFrame window frame)
    intervals reverse ci time

end LNF.Reducible.DfsD3
