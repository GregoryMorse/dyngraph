module

public import LNF.Reducible.SourceDfsClockTimestamps

public section

/-! Literal ci[1]=max(ci[1],dfs_int[v][1]) and current clock transport
    through normal private stores. Source roles derive all heap frames.
    Source top/f/u binding uses actual private dictionary/array reads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

def timestampStorage_afterPrivateRole {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value}
    (storage : TimestampStorage owners heap intervals reverse) (token : Nat)
    (frame : RoleHeapFrame owners heap after (.privateStorage token)) : TimestampStorage owners after intervals reverse where
  intervalAddress := storage.intervalAddress
  intervalReference := storage.intervalReference
  intervalOwned := storage.intervalOwned
  intervalEntries := storage.intervalEntries
  intervalOrder := storage.intervalOrder
  intervalHeap := (frame storage.intervalAddress .intervalDictionary storage.intervalOwned (by intro same; cases same)).trans storage.intervalHeap
  reverseAddress := storage.reverseAddress
  reverseReference := storage.reverseReference
  reverseOwned := storage.reverseOwned
  cellsOwned := by
    intro node cell read
    have same := frame storage.intervalAddress .intervalDictionary storage.intervalOwned (by intro impossible; cases impossible)
    have beforeRead : readSubscript heap intervals (.integer node) = some cell :=
      by simpa only [storage.intervalReference, readSubscript, same] using read
    exact storage.cellsOwned node cell beforeRead

theorem clockEvent_afterPrivateRole {before : OwnedHeap} {after : Heap} {layout : ClockLayout N} {clock : HybridClock N}
    (memory : ClockEventMemory before layout clock) (token : Nat)
    (frame : RoleHeapFrame before.owners before.heap after (.privateStorage token)) :
    ClockEventMemory ⟨after, before.owners⟩ layout clock := by
  obtain ⟨storage⟩ := memory.storage
  obtain ⟨entries, order, typed⟩ := memory.reverseTyped
  have intervals := frame layout.intervals .intervalDictionary (clockEvent_intervalOwner memory) (by intro same; cases same)
  have reverse := frame layout.reverse .reverseDictionary (clockEvent_reverseOwner memory) (by intro same; cases same)
  refine ⟨⟨timestampStorage_afterPrivateRole storage token frame⟩, ?_, ?_, ⟨entries, order, reverse.trans typed⟩, ?_⟩
  · intro node
    simpa only [readSubscript, intervals] using memory.cellRead node
  · intro node
    exact (frame (layout.cell node) (.intervalList (layout.label node)) (clockEvent_cellsOwner memory node)
      (by intro same; cases same)).trans (memory.cells node)
  · intro stamp
    simpa only [readSubscript, reverse] using memory.reverseRead stamp

theorem sourceClock_afterPrivateRole {before : OwnedHeap} {after : Heap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory before env layout window clock) (token : Nat)
    (different : token ≠ 4) (frame : RoleHeapFrame before.owners before.heap after (.privateStorage token)) :
    SourceClockMemory ⟨after, before.owners⟩ env layout window clock := by
  have roleDifferent : privateWindowRole ≠ .privateStorage token := by
    intro same
    exact different (StorageRole.privateStorage.inj same).symm
  exact ⟨clockEvent_afterPrivateRole memory.events token frame,
    ⟨memory.ci.owned, (frame window privateWindowRole memory.ci.owned roleDifferent).trans memory.ci.array⟩,
    memory.bindings⟩

theorem integer_max_naturals (first second : Nat) : max (first : Int) (second : Int) = (max first second : Nat) := by
  omega

@[expose] def widenedHybridClock (clock : HybridClock N) (node : N) : HybridClock N :=
  { clock with windowHigh := max clock.windowHigh (clock.post node) }

theorem sourceClock_afterWindow {before : OwnedHeap} {after : Heap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory before env layout window clock) (node : N)
    (run : arraySet before.heap (.reference window) 1 (.integer ((max clock.windowHigh (clock.post node) : Nat) : Int)) = some after) :
    SourceClockMemory ⟨after, before.owners⟩ env layout window (widenedHybridClock clock node) ∧
      RoleHeapFrame before.owners before.heap after privateWindowRole := by
  have frame := arraySet_roleFrame memory.ci.array memory.ci.owned run
  have events := clockEvent_afterPrivateRole memory.events 4 frame
  refine ⟨⟨⟨events.storage, events.cellRead, events.cells, events.reverseTyped, events.reverseRead⟩,
    ⟨memory.ci.owned, ?_⟩, ⟨memory.bindings.intervals, memory.bindings.reverse, memory.bindings.ci, memory.bindings.time⟩⟩, frame⟩
  rw [arraySet_result memory.ci.array run]
  simp [replaceObject, widenedHybridClock]

@[expose] def clockWindowWidenStatement (heap : Heap) (env : Environment) (node : Int) : Option Heap := do
  let window ← env "ci"
  let high ← readSubscript heap window (.integer 1)
  let intervals ← env "dfs_int"
  let post ← intervalSlotRead heap intervals node 1
  match high, post with
  | .integer oldHigh, .integer oldPost => arraySet heap window 1 (.integer (max oldHigh oldPost))
  | _, _ => none

theorem clockWindowWiden_projection {before : OwnedHeap} {after : Heap} {env : Environment} {layout : ClockLayout N}
    {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory before env layout window clock) (node : N)
    (run : clockWindowWidenStatement before.heap env (layout.label node) = some after) :
    SourceClockMemory ⟨after, before.owners⟩ env layout window (widenedHybridClock clock node) ∧
      RoleHeapFrame before.owners before.heap after privateWindowRole := by
  have high := (clockWindow_slotReads memory.ci).2
  have post := (clockEvent_slotRead memory.events node).2
  have actual : arraySet before.heap (.reference window) 1 (.integer ((max clock.windowHigh (clock.post node) : Nat) : Int)) = some after := by
    simpa [clockWindowWidenStatement, memory.bindings.ci, high, memory.bindings.intervals, post, integer_max_naturals] using run
  exact sourceClock_afterWindow memory node actual

theorem privateHybrid_afterWindow {before : HeapHybridState N} {after : Heap} {label : N → Int}
    {stackAddress visitedAddress : Nat} {slots : List (PrivateFrameSlot N)}
    (memory : PrivateHybridMemory label stackAddress visitedAddress slots before)
    (frame : RoleHeapFrame before.storage.owners before.storage.heap after privateWindowRole) :
    PrivateHybridMemory label stackAddress visitedAddress slots ⟨⟨after, before.storage.owners⟩, before.control, before.buffers⟩ := by
  exact ⟨privateStack_afterRoleFrame memory.stack frame (by decide) (by decide) (by decide),
    privateVisited_afterRoleFrame memory.visited frame (by decide), memory.frames, memory.buffers⟩

@[expose] def bindHybridTop (heap : Heap) (env : Environment) (stack : Value) : Option Environment := do
  let frame ← arrayLastRead heap stack
  let node ← stringKeyRead heap frame "u"
  pure (bindEnvironment (bindEnvironment env "f" frame) "u" node)

theorem bindHybridTop_projection {state : OwnedHeap} {env next : Environment} {label : N → Int}
    {stackAddress : Nat} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : PrivateStackMemory state label stackAddress (top :: rest))
    (run : bindHybridTop state.heap env (.reference stackAddress) = some next) :
    next "f" = some (.reference top.address) ∧ next "u" = some (.integer (label top.frame.node)) ∧
      (∀ name, name ≠ "f" → name ≠ "u" → next name = env name) := by
  have topMemory := memory.frames top (by simp)
  have equal : next = bindEnvironment (bindEnvironment env "f" (.reference top.address)) "u" (.integer (label top.frame.node)) := by
    simpa [bindHybridTop, privateStack_topRead memory, topMemory.nodeRead] using run.symm
  rw [equal]
  exact ⟨by simp [bindEnvironment], by simp [bindEnvironment], by intro name nf nu; simp [bindEnvironment, nf, nu]⟩

theorem clockEnvironment_bindTop {env next : Environment} {layout : ClockLayout N} {window : Nat} {clock : HybridClock N}
    (memory : ClockEnvironment env layout window clock)
    (frame : ∀ name, name ≠ "f" → name ≠ "u" → next name = env name) : ClockEnvironment next layout window clock := by
  exact ⟨(frame "dfs_int" (by decide) (by decide)).trans memory.intervals,
    (frame "dfs_revint" (by decide) (by decide)).trans memory.reverse,
    (frame "ci" (by decide) (by decide)).trans memory.ci,
    (frame "ts" (by decide) (by decide)).trans memory.time⟩

end LNF.Reducible.DfsD3
