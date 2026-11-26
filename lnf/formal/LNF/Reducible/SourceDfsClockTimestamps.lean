module

public import LNF.Reducible.SourceDfsClockStart

public section

/-! Actual two-slot/reverse writes construct the complete current event view.
    All other cells, ci and private objects are framed from their source roles.
    The environment ts increment is the literal last statement of the block. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def timestampClock [DecidableEq N] (clock : HybridClock N) (node : N) (entry : Bool) : HybridClock N :=
  let next := { clock with reverse := fun stamp => if stamp = clock.time then some node else clock.reverse stamp, time := clock.time + 1 }
  if entry then { next with pre := fun current => if current = node then clock.time else clock.pre current }
  else { next with post := fun current => if current = node then clock.time else clock.post current }

theorem arraySet_result {heap after : Heap} {address index : Nat} {values : List Value} {value : Value}
    (typed : heap address = some (.array values))
    (run : arraySet heap (.reference address) index value = some after) :
    after = replaceObject heap address (.array (values.set index value)) := by
  by_cases bound : index < values.length
  · simpa [arraySet, typed, bound] using run.symm
  · simp [arraySet, typed, bound] at run

theorem arraySet_roleFrame {owners : StorageOwners} {heap after : Heap} {address index : Nat}
    {values : List Value} {value : Value} {role : StorageRole}
    (typed : heap address = some (.array values)) (owned : owners address = some role)
    (run : arraySet heap (.reference address) index value = some after) : RoleHeapFrame owners heap after role := by
  rw [arraySet_result typed run]
  exact replaceOwned_roleFrame _ owned

theorem dictionaryWrite_roleFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {entries : Int → Option Value} {order : List Int} {key : Int} {value : Value} {role : StorageRole}
    (typed : heap address = some (.dictionary entries order)) (owned : owners address = some role)
    (run : dictionaryWrite heap (.reference address) key value = some after) : RoleHeapFrame owners heap after role := by
  have effect : after = replaceObject heap address (.dictionary
      (fun current => if current = key then some value else entries current)
      (if entries key = none then order ++ [key] else order)) := by
    simpa [dictionaryWrite, typed] using run.symm
  rw [effect]
  exact replaceOwned_roleFrame _ owned

theorem clockTimestamp_privateFrame {before : OwnedHeap} {after : Heap} {layout : ClockLayout N}
    {clock : HybridClock N} (memory : ClockEventMemory before layout clock) (node : N) (index : Nat)
    (run : TimestampHeapRun (.reference layout.intervals) (.reference layout.reverse) (layout.label node)
      index clock.time before.heap after) : PrivateStorageFrame before ⟨after, before.owners⟩ := by
  cases run with
  | @write middle after cell lookup slot reverseWrite =>
    have same : cell = .reference (layout.cell node) := Option.some.inj (lookup.symm.trans (memory.cellRead node))
    rw [same] at slot
    have first := arraySet_roleFrame (memory.cells node) (clockEvent_cellsOwner memory node) slot
    obtain ⟨entries, order, typed⟩ := memory.reverseTyped
    have middleTyped : middle layout.reverse = some (.dictionary entries order) :=
      (arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ typed).trans typed
    have last := dictionaryWrite_roleFrame middleTyped (clockEvent_reverseOwner memory) reverseWrite
    intro address token owned
    exact ⟨(last address (.privateStorage token) owned (by intro impossible; cases impossible)).trans
      (first address (.privateStorage token) owned (by intro impossible; cases impossible)), rfl⟩

theorem clockEvent_afterTimestamp [DecidableEq N] {before : OwnedHeap} {after : Heap} {layout : ClockLayout N}
    {clock : HybridClock N} (memory : ClockEventMemory before layout clock) (node : N) (entry : Bool)
    (run : TimestampHeapRun (.reference layout.intervals) (.reference layout.reverse) (layout.label node)
      (if entry then 0 else 1) clock.time before.heap after) :
    ClockEventMemory ⟨after, before.owners⟩ layout (timestampClock clock node entry) := by
  obtain ⟨storage⟩ := memory.storage
  have intervalFrame : after layout.intervals = before.heap layout.intervals := by
    have frame := timestampHeapRun_interval_frame storage run
    have address : layout.intervals = storage.intervalAddress := Value.reference.inj storage.intervalReference
    simpa [address] using frame
  have afterStorage := timestampStorage_afterRun storage run
  cases run with
  | @write middle after cell lookup slot reverseWrite =>
    have same : cell = .reference (layout.cell node) := Option.some.inj (lookup.symm.trans (memory.cellRead node))
    rw [same] at slot
    have slotEffect := arraySet_result (memory.cells node) slot
    obtain ⟨entries, order, typed⟩ := memory.reverseTyped
    have middleTyped : middle layout.reverse = some (.dictionary entries order) :=
      (arrayMutation_dictionary _ _ (arraySet_mutation slot) _ _ _ typed).trans typed
    have reverseHeap := dictionaryWrite_dictionary middle after layout.reverse entries order clock.time
      (.integer (layout.label node)) middleTyped reverseWrite
    refine ⟨⟨afterStorage⟩, ?_, ?_, ⟨_, _, reverseHeap⟩, ?_⟩
    · intro current
      simpa only [readSubscript, intervalFrame] using memory.cellRead current
    · intro current
      have reverseFrame := dictionaryWrite_other_owner_frame (clockEvent_reverseOwner memory)
        (clockEvent_cellsOwner memory current) (by intro impossible; cases impossible) reverseWrite
      by_cases equal : current = node
      · subst current
        change after (layout.cell node) = some (.array
          [.integer ((timestampClock clock node entry).pre node), .integer ((timestampClock clock node entry).post node)])
        rw [reverseFrame, slotEffect]
        cases entry <;> simp [timestampClock, replaceObject]
      · have differentRole : StorageRole.intervalList (layout.label current) ≠ .intervalList (layout.label node) := by
          intro equalRole
          exact equal (layout.injective (StorageRole.intervalList.inj equalRole))
        have differentAddress := storage_roles_separate before.owners (layout.cell current) (layout.cell node)
          (.intervalList (layout.label current)) (.intervalList (layout.label node))
          (clockEvent_cellsOwner memory current) (clockEvent_cellsOwner memory node) differentRole
        have middleFrame : middle (layout.cell current) = before.heap (layout.cell current) := by
          rw [slotEffect]
          exact replaceObject_other _ _ _ _ differentAddress
        have actual := reverseFrame.trans (middleFrame.trans (memory.cells current))
        cases entry <;> simpa [timestampClock, equal] using actual
    · intro stamp
      have oldRead : entries (stamp : Int) = encodedClockNode layout.label (clock.reverse stamp) :=
        by simpa [readSubscript, typed] using memory.reverseRead stamp
      cases entry <;> by_cases equal : stamp = clock.time <;>
        simp [readSubscript, reverseHeap, timestampClock, encodedClockNode, equal, oldRead, Int.ofNat_inj]

theorem sourceClock_afterTimestamp [DecidableEq N] {before : OwnedHeap} {after : Heap}
    {env : Environment} {layout : ClockLayout N} {window : Nat} {clock : HybridClock N}
    (memory : SourceClockMemory before env layout window clock) (node : N) (entry : Bool)
    (run : TimestampHeapRun (.reference layout.intervals) (.reference layout.reverse) (layout.label node)
      (if entry then 0 else 1) clock.time before.heap after) :
    SourceClockMemory ⟨after, before.owners⟩ (bindEnvironment env "ts" (.integer (clock.time + 1)))
      layout window (timestampClock clock node entry) := by
  have privateFrame := clockTimestamp_privateFrame memory.events node (if entry then 0 else 1) run
  have windowHeap := (privateFrame window 4 memory.ci.owned).1.trans memory.ci.array
  refine ⟨clockEvent_afterTimestamp memory.events node entry run, ⟨memory.ci.owned, ?_⟩, ?_⟩
  · cases entry <;> simpa [timestampClock] using windowHeap
  · cases entry <;> exact ⟨by simpa [bindEnvironment] using memory.bindings.intervals,
      by simpa [bindEnvironment] using memory.bindings.reverse, by simpa [bindEnvironment] using memory.bindings.ci,
      by simp [bindEnvironment, timestampClock]⟩

@[expose] def clockTimestampStatement (heap : Heap) (env : Environment) (node : Int) (index : Nat) : Option (Heap × Environment) := do
  let intervals ← env "dfs_int"
  let reverse ← env "dfs_revint"
  let time ← env "ts"
  match time with
  | .integer stamp =>
    let cell ← readSubscript heap intervals (.integer node)
    let middle ← arraySet heap cell index (.integer stamp)
    let after ← dictionaryWrite middle reverse stamp (.integer node)
    pure (after, bindEnvironment env "ts" (.integer (stamp + 1)))
  | _ => none

theorem clockTimestampStatement_projection [DecidableEq N] {before : OwnedHeap} {after : Heap} {env next : Environment}
    {layout : ClockLayout N} {window : Nat} {clock : HybridClock N}
    (memory : SourceClockMemory before env layout window clock) (node : N) (entry : Bool)
    (run : clockTimestampStatement before.heap env (layout.label node) (if entry then 0 else 1) = some (after, next)) :
    SourceClockMemory ⟨after, before.owners⟩ next layout window (timestampClock clock node entry) ∧
      PrivateStorageFrame before ⟨after, before.owners⟩ := by
  simp [clockTimestampStatement, memory.bindings.intervals, memory.bindings.reverse, memory.bindings.time,
    memory.events.cellRead node] at run
  cases slot : arraySet before.heap (.reference (layout.cell node)) (if entry then 0 else 1) (.integer clock.time) with
  | none => simp [slot] at run
  | some middle =>
    cases reverseWrite : dictionaryWrite middle (.reference layout.reverse) clock.time (.integer (layout.label node)) with
    | none => simp [slot, reverseWrite] at run
    | some produced =>
      have same : produced = after ∧ bindEnvironment env "ts" (.integer (clock.time + 1)) = next := by
        simpa [slot, reverseWrite] using run
      rcases same with ⟨equalHeap, equalEnv⟩
      subst produced
      subst next
      have actual : TimestampHeapRun (.reference layout.intervals) (.reference layout.reverse) (layout.label node)
          (if entry then 0 else 1) clock.time before.heap after :=
        .write (memory.events.cellRead node) slot reverseWrite
      exact ⟨sourceClock_afterTimestamp memory node entry actual,
        clockTimestamp_privateFrame memory.events node (if entry then 0 else 1) actual⟩

end LNF.Reducible.DfsD3
