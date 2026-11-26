module

public import LNF.Reducible.SourceDfsPrivateMutations
import LNF.Reducible.SourceDfsClockConstruction

public section

/-! Complete CURRENT clock payload reads and ci/ts source bindings. Arrays
    contain the actual two source slots; reverse reads include absence. Fresh
    allocation and actual normal Tree frames construct the next views. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure ClockLayout (N : Type u) where
  label : N → Int
  injective : Function.Injective label
  intervals : Nat
  reverse : Nat
  cell : N → Nat

@[expose] def encodedClockNode (label : N → Int) (node : Option N) : Option Value :=
  node.map (fun current => .integer (label current))

structure ClockEventMemory (state : OwnedHeap) (layout : ClockLayout N) (clock : HybridClock N) : Prop where
  storage : Nonempty (TimestampStorage state.owners state.heap (.reference layout.intervals) (.reference layout.reverse))
  cellRead : ∀ node, readSubscript state.heap (.reference layout.intervals) (.integer (layout.label node)) =
    some (.reference (layout.cell node))
  cells : ∀ node, state.heap (layout.cell node) = some (.array [.integer (clock.pre node), .integer (clock.post node)])
  reverseTyped : ∃ entries order, state.heap layout.reverse = some (.dictionary entries order)
  reverseRead : ∀ stamp : Nat, readSubscript state.heap (.reference layout.reverse) (.integer stamp) =
    encodedClockNode layout.label (clock.reverse stamp)

@[expose] def privateWindowRole : StorageRole := .privateStorage 4

structure ClockWindowMemory (state : OwnedHeap) (address : Nat) (clock : HybridClock N) : Prop where
  owned : state.owners address = some privateWindowRole
  array : state.heap address = some (.array [.integer clock.windowLow, .integer clock.windowHigh])

structure ClockEnvironment (env : Environment) (layout : ClockLayout N) (window : Nat) (clock : HybridClock N) : Prop where
  intervals : env "dfs_int" = some (.reference layout.intervals)
  reverse : env "dfs_revint" = some (.reference layout.reverse)
  ci : env "ci" = some (.reference window)
  time : env "ts" = some (.integer clock.time)

structure SourceClockMemory (state : OwnedHeap) (env : Environment) (layout : ClockLayout N)
    (window : Nat) (clock : HybridClock N) : Prop where
  events : ClockEventMemory state layout clock
  ci : ClockWindowMemory state window clock
  bindings : ClockEnvironment env layout window clock

@[expose] def bindEnvironment (env : Environment) (name : String) (value : Value) : Environment :=
  fun current => if current = name then some value else env current

theorem clockEvent_intervalOwner {state : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory state layout clock) : state.owners layout.intervals = some .intervalDictionary := by
  obtain ⟨storage⟩ := memory.storage
  have address : layout.intervals = storage.intervalAddress := Value.reference.inj storage.intervalReference
  simpa [address] using storage.intervalOwned

theorem clockEvent_reverseOwner {state : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory state layout clock) : state.owners layout.reverse = some .reverseDictionary := by
  obtain ⟨storage⟩ := memory.storage
  have address : layout.reverse = storage.reverseAddress := Value.reference.inj storage.reverseReference
  simpa [address] using storage.reverseOwned

theorem clockEvent_cellsOwner {state : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory state layout clock) (node : N) :
    state.owners (layout.cell node) = some (.intervalList (layout.label node)) := by
  obtain ⟨storage⟩ := memory.storage
  obtain ⟨address, same, owned⟩ := storage.cellsOwned (layout.label node) _ (memory.cellRead node)
  have addressEqual : layout.cell node = address := Value.reference.inj same
  simpa [addressEqual] using owned

theorem clockEvent_intervalTyped {state : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory state layout clock) :
    ∃ entries order, state.heap layout.intervals = some (.dictionary entries order) := by
  obtain ⟨storage⟩ := memory.storage
  have address : layout.intervals = storage.intervalAddress := Value.reference.inj storage.intervalReference
  exact ⟨storage.intervalEntries, storage.intervalOrder, by simpa [address] using storage.intervalHeap⟩

theorem clockEvent_slotRead {state : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory state layout clock) (node : N) :
    intervalSlotRead state.heap (.reference layout.intervals) (layout.label node) 0 = some (.integer (clock.pre node)) ∧
    intervalSlotRead state.heap (.reference layout.intervals) (layout.label node) 1 = some (.integer (clock.post node)) := by
  simp only [intervalSlotRead, memory.cellRead node, Option.bind_some]
  simp [readSubscript, memory.cells node]

theorem sourceClock_entryReads {state : OwnedHeap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory state env layout window clock)
    (children : ChildLayout N) (labels : children.label = layout.label) (target node : N) :
    EntryClockReads state.heap children (.reference layout.intervals) clock target node := by
  exact ⟨by simpa [labels] using (clockEvent_slotRead memory.events node).1,
    by simpa [labels] using (clockEvent_slotRead memory.events target).1⟩

theorem sourceClock_candidateReads {state : OwnedHeap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory state env layout window clock)
    (children : ChildLayout N) (labels : children.label = layout.label) (node : N) :
    CandidateClockReads state.heap children (.reference layout.intervals) clock node := by
  exact ⟨by simpa [labels] using (clockEvent_slotRead memory.events node).1,
    by simpa [labels] using (clockEvent_slotRead memory.events node).2⟩

theorem clockWindow_slotReads {state : OwnedHeap} {address : Nat} {clock : HybridClock N}
    (memory : ClockWindowMemory state address clock) :
    readSubscript state.heap (.reference address) (.integer 0) = some (.integer clock.windowLow) ∧
    readSubscript state.heap (.reference address) (.integer 1) = some (.integer clock.windowHigh) := by
  simp [readSubscript, memory.array]

theorem clockEvent_afterAllocation {before after : OwnedHeap} {layout : ClockLayout N} {clock : HybridClock N}
    {address : Nat} {role : StorageRole} {object : Object} (live : StorageLive before)
    (memory : ClockEventMemory before layout clock) (run : allocateOwned before address role object = some after) :
    ClockEventMemory after layout clock := by
  obtain ⟨storage⟩ := memory.storage
  obtain ⟨entries, order, typed⟩ := memory.reverseTyped
  have intervals := allocateOwned_old_frame live (clockEvent_intervalOwner memory) run
  have reverse := allocateOwned_old_frame live (clockEvent_reverseOwner memory) run
  refine ⟨⟨timestampStorage_afterAllocation live storage run⟩, ?_, ?_, ⟨entries, order, reverse.1.trans typed⟩, ?_⟩
  · intro node
    simpa only [readSubscript, intervals.1] using memory.cellRead node
  · intro node
    exact (allocateOwned_old_frame live (clockEvent_cellsOwner memory node) run).1.trans (memory.cells node)
  · intro stamp
    simpa only [readSubscript, reverse.1] using memory.reverseRead stamp

theorem clockWindow_afterAllocation {before after : OwnedHeap} {window address : Nat} {clock : HybridClock N}
    {role : StorageRole} {object : Object} (live : StorageLive before) (memory : ClockWindowMemory before window clock)
    (run : allocateOwned before address role object = some after) : ClockWindowMemory after window clock := by
  have frame := allocateOwned_old_frame live memory.owned run
  exact ⟨frame.2.trans memory.owned, frame.1.trans memory.array⟩

theorem clockEvent_afterTreeFrame {before : OwnedHeap} {after : Heap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory before layout clock) (frame : ClockStorageFrame before.owners before.heap after) :
    ClockEventMemory ⟨after, before.owners⟩ layout clock := by
  obtain ⟨storage⟩ := memory.storage
  obtain ⟨entries, order, typed⟩ := memory.reverseTyped
  have intervals := frame layout.intervals .intervalDictionary (clockEvent_intervalOwner memory) rfl
  have reverse := frame layout.reverse .reverseDictionary (clockEvent_reverseOwner memory) rfl
  refine ⟨⟨timestampStorage_afterTreeFrame storage frame⟩, ?_, ?_, ⟨entries, order, reverse.trans typed⟩, ?_⟩
  · intro node
    simpa only [readSubscript, intervals] using memory.cellRead node
  · intro node
    exact (frame (layout.cell node) (.intervalList (layout.label node)) (clockEvent_cellsOwner memory node) rfl).trans (memory.cells node)
  · intro stamp
    simpa only [readSubscript, reverse] using memory.reverseRead stamp

theorem clockWindow_afterTreeFrame {before : OwnedHeap} {after : Heap} {address : Nat} {clock : HybridClock N}
    (memory : ClockWindowMemory before address clock) (frame : ClockStorageFrame before.owners before.heap after) :
    ClockWindowMemory ⟨after, before.owners⟩ address clock :=
  ⟨memory.owned, (frame address privateWindowRole memory.owned rfl).trans memory.array⟩

theorem sourceClock_afterTreeFrame {before : OwnedHeap} {after : Heap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory before env layout window clock)
    (frame : ClockStorageFrame before.owners before.heap after) :
    SourceClockMemory ⟨after, before.owners⟩ env layout window clock :=
  ⟨clockEvent_afterTreeFrame memory.events frame, clockWindow_afterTreeFrame memory.ci frame, memory.bindings⟩

end LNF.Reducible.DfsD3
