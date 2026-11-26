module

public import LNF.Reducible.SourceDfsGraphCopy

public section

/-! Actual conditional entry/exit timestamp blocks. Guards are computed from
    current heap/environment reads; OptionalTimestampRun is an OUTPUT. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem clockTimestampStatement_trace {before : OwnedHeap} {after : Heap} {env next : Environment}
    {layout : ClockLayout N} {window : Nat} {clock : HybridClock N}
    (memory : SourceClockMemory before env layout window clock) (node : N) (index : Nat)
    (run : clockTimestampStatement before.heap env (layout.label node) index = some (after, next)) :
    TimestampHeapRun (.reference layout.intervals) (.reference layout.reverse) (layout.label node) index
      clock.time before.heap after ∧ next = bindEnvironment env "ts" (.integer (clock.time + 1)) := by
  simp [clockTimestampStatement, memory.bindings.intervals, memory.bindings.reverse, memory.bindings.time,
    memory.events.cellRead node] at run
  cases slot : arraySet before.heap (.reference (layout.cell node)) index (.integer clock.time) with
  | none => simp [slot] at run
  | some middle =>
    cases reverseWrite : dictionaryWrite middle (.reference layout.reverse) clock.time (.integer (layout.label node)) with
    | none => simp [slot, reverseWrite] at run
    | some produced =>
      have same : produced = after ∧ bindEnvironment env "ts" (.integer (clock.time + 1)) = next := by
        simpa [slot, reverseWrite] using run
      rcases same with ⟨equalHeap, equalEnv⟩
      subst produced
      exact ⟨.write (memory.events.cellRead node) slot reverseWrite, equalEnv.symm⟩

@[expose] def sourceEntryTimestamp (heap : Heap) (env : Environment) : Option (Heap × Environment) := do
  let intervals ← env "dfs_int"
  let node ← env "u"
  let target ← env "t"
  match node, target with
  | .integer u, .integer t =>
    let current ← intervalSlotRead heap intervals u 0
    let boundary ← intervalSlotRead heap intervals t 0
    match current, boundary with
    | .integer pre, .integer targetPre =>
      if targetPre ≤ pre then clockTimestampStatement heap env u 0 else some (heap, env)
    | _, _ => none
  | _, _ => none

@[expose] def sourceExitTimestamp (heap : Heap) (env : Environment) : Option (Heap × Environment) := do
  let intervals ← env "dfs_int"
  let node ← env "u"
  let window ← env "ci"
  match node with
  | .integer u =>
    let current ← intervalSlotRead heap intervals u 1
    let boundary ← readSubscript heap window (.integer 1)
    match current, boundary with
    | .integer post, .integer high =>
      if post ≤ high then clockTimestampStatement heap env u 1 else some (heap, env)
    | _, _ => none
  | _ => none

theorem sourceEntryTimestamp_projection [DecidableEq N] {before : OwnedHeap} {after : Heap} {env next : Environment}
    {layout : ClockLayout N} {window : Nat} {state : HybridState N} (node target : N)
    (memory : SourceClockMemory before env layout window state.clock)
    (uRead : env "u" = some (.integer (layout.label node))) (tRead : env "t" = some (.integer (layout.label target)))
    (run : sourceEntryTimestamp before.heap env = some (after, next)) :
    SourceClockMemory ⟨after, before.owners⟩ next layout window (hybridEntry state target node).clock ∧
      OptionalTimestampRun (.reference layout.intervals) (.reference layout.reverse) (layout.label node) 0 state.clock.time
        (state.clock.pre node ≥ state.clock.pre target) before ⟨after, before.owners⟩ ∧
      PrivateStorageFrame before ⟨after, before.owners⟩ := by
  have pre := (clockEvent_slotRead memory.events node).1
  have targetPre := (clockEvent_slotRead memory.events target).1
  simp [sourceEntryTimestamp, memory.bindings.intervals, uRead, tRead, pre, targetPre, Int.ofNat_le] at run
  by_cases enabled : state.clock.pre node ≥ state.clock.pre target
  · have timestamp : clockTimestampStatement before.heap env (layout.label node) 0 = some (after, next) := by
      simpa [enabled] using run
    obtain ⟨actual, environment⟩ := clockTimestampStatement_trace memory node 0 timestamp
    obtain ⟨view, frame⟩ := clockTimestampStatement_projection memory node true timestamp
    exact ⟨by simpa [hybridEntry, timestampClock, enabled] using view, .write enabled actual, frame⟩
  · have same : before.heap = after ∧ env = next := by simpa [enabled] using run
    rcases same with ⟨equalHeap, equalEnv⟩
    subst after
    subst next
    exact ⟨by simpa [hybridEntry, enabled] using memory, .skip before enabled, by intro address token owned; exact ⟨rfl, rfl⟩⟩

theorem sourceExitTimestamp_projection [DecidableEq N] {before : OwnedHeap} {after : Heap} {env next : Environment}
    {layout : ClockLayout N} {window : Nat} {state : HybridState N} (node : N) (rest : List (HybridFrame N))
    (memory : SourceClockMemory before env layout window state.clock)
    (uRead : env "u" = some (.integer (layout.label node)))
    (run : sourceExitTimestamp before.heap env = some (after, next)) :
    SourceClockMemory ⟨after, before.owners⟩ next layout window (hybridExit state node rest).clock ∧
      OptionalTimestampRun (.reference layout.intervals) (.reference layout.reverse) (layout.label node) 1 state.clock.time
        (state.clock.post node ≤ state.clock.windowHigh) before ⟨after, before.owners⟩ ∧
      PrivateStorageFrame before ⟨after, before.owners⟩ := by
  have post := (clockEvent_slotRead memory.events node).2
  have high := (clockWindow_slotReads memory.ci).2
  simp [sourceExitTimestamp, memory.bindings.intervals, uRead, memory.bindings.ci, post, high, Int.ofNat_le] at run
  by_cases enabled : state.clock.post node ≤ state.clock.windowHigh
  · have timestamp : clockTimestampStatement before.heap env (layout.label node) 1 = some (after, next) := by
      simpa [enabled] using run
    obtain ⟨actual, environment⟩ := clockTimestampStatement_trace memory node 1 timestamp
    obtain ⟨view, frame⟩ := clockTimestampStatement_projection memory node false timestamp
    exact ⟨by simpa [hybridExit, timestampClock, enabled] using view, .write enabled actual, frame⟩
  · have same : before.heap = after ∧ env = next := by simpa [enabled] using run
    rcases same with ⟨equalHeap, equalEnv⟩
    subst after
    subst next
    exact ⟨by simpa [hybridExit, enabled] using memory, .skip before enabled, by intro address token owned; exact ⟨rfl, rfl⟩⟩

theorem clockBlock_environment_frame {before : OwnedHeap} {after : Heap} {env next : Environment}
    {layout : ClockLayout N} {window : Nat} {clock : HybridClock N} (memory : SourceClockMemory before env layout window clock)
    (node : N) (index : Nat) (run : clockTimestampStatement before.heap env (layout.label node) index = some (after, next)) :
    ∀ name, name ≠ "ts" → next name = env name := by
  have environment := (clockTimestampStatement_trace memory node index run).2
  intro name different
  simp [environment, bindEnvironment, different]

end LNF.Reducible.DfsD3
