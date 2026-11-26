module

public import LNF.Reducible.SourceDfsLoopCandidate

public section

/-! Actual initialized-frame length guard, old-index child selection, same-frame
    increment and v binding. Selection and candidate admissibility are outputs
    from before memory plus the literal normal statement, never guard premises. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem privateBuffer_initialized {state : OwnedHeap} {label : N → Int} {nodes : List N} {buffer : Option Nat}
    (memory : PrivateBufferMemory state label (some nodes) buffer) :
    ∃ address, buffer = some address ∧ state.heap address = some (.array (encodeNodes label nodes)) ∧
      state.owners address = some privateBufferRole := by
  cases memory with
  | initialized array owned => exact ⟨_, rfl, array, owned⟩

@[expose] def sourceArrayLength (heap : Heap) (receiver : Value) : Option Value :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array values) => some (.integer values.length)
    | _ => none
  | _ => none

@[expose] def sourceFrameFinished (heap : Heap) (env : Environment) : Option Bool := do
  let frame ← env "f"
  let index ← stringKeyRead heap frame "idx"
  let children ← stringKeyRead heap frame "children"
  let length ← sourceArrayLength heap children
  integerValuesLE length index

theorem sourceFrameFinished_projection {state : OwnedHeap} {env : Environment} {label : N → Int}
    {top : PrivateFrameSlot N} {nodes : List N} (memory : PrivateFrameMemory state label top)
    (initialized : top.frame.children = some nodes) (frameRead : env "f" = some (.reference top.address)) :
    sourceFrameFinished state.heap env = some (decide (nodes.length ≤ top.frame.index)) := by
  have bufferView : PrivateBufferMemory state label (some nodes) top.buffer := initialized ▸ memory.bufferView
  obtain ⟨address, buffer, array, owned⟩ := privateBuffer_initialized bufferView
  simp [sourceFrameFinished, frameRead, memory.indexRead, memory.childrenRead, buffer, privateBufferValue,
    sourceArrayLength, array, encodeNodes, integerValuesLE, Int.ofNat_le]

theorem privateBuffer_index_read {state : OwnedHeap} {label : N → Int} {nodes : List N} {address index : Nat}
    (array : state.heap address = some (.array (encodeNodes label nodes))) :
    readSubscript state.heap (.reference address) (.integer index) =
      (nodes[index]?).map (fun node => Value.integer (label node)) := by
  simp [readSubscript, array, encodeNodes, List.getElem?_map]

@[expose] def sourceSelectAndAdvance (heap : Heap) (env : Environment) : Option (Heap × Environment) := do
  let frame ← env "f"
  let children ← stringKeyRead heap frame "children"
  let index ← stringKeyRead heap frame "idx"
  let child ← readSubscript heap children index
  let advanceFrame ← env "f"
  let after ← privateFrameAdvanceHeap heap advanceFrame
  pure (after, bindEnvironment env "v" child)

@[expose] def advancedHeapHybrid (before : HeapHybridState N) (top : PrivateFrameSlot N)
    (rest : List (PrivateFrameSlot N)) (after : Heap) : HeapHybridState N :=
  ⟨⟨after, before.storage.owners⟩,
    { before.control with stack := (advanceHybridFrame top.frame) :: rest.map (fun slot => slot.frame) }, before.buffers⟩

theorem sourceSelectAndAdvance_projection {before : HeapHybridState N} {after : Heap} {env next : Environment}
    {label : N → Int} {stackAddress visitedAddress : Nat} {top : PrivateFrameSlot N}
    {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (memory : PrivateHybridMemory label stackAddress visitedAddress (top :: rest) before)
    (initialized : top.frame.children = some nodes) (frameRead : env "f" = some (.reference top.address))
    (run : sourceSelectAndAdvance before.storage.heap env = some (after, next)) :
    ∃ node, nodes[top.frame.index]? = some node ∧ next = bindEnvironment env "v" (.integer (label node)) ∧
      privateFrameAdvanceHeap before.storage.heap (.reference top.address) = some after ∧
      RoleHeapFrame before.storage.owners before.storage.heap after privateFrameRole ∧
      PrivateHybridMemory label stackAddress visitedAddress (advancedPrivateSlot top :: rest)
        (advancedHeapHybrid before top rest after) ∧
      (∀ name, name ≠ "v" → next name = env name) := by
  have topMemory := memory.stack.frames top (by simp)
  have bufferView : PrivateBufferMemory before.storage label (some nodes) top.buffer := initialized ▸ topMemory.bufferView
  obtain ⟨address, buffer, array, owned⟩ := privateBuffer_initialized bufferView
  have indexRead := privateBuffer_index_read (index := top.frame.index) array
  cases selected : nodes[top.frame.index]? with
  | none =>
    simp [sourceSelectAndAdvance, frameRead, topMemory.childrenRead, buffer, privateBufferValue,
      topMemory.indexRead, indexRead, selected] at run
  | some node =>
    cases increment : privateFrameAdvanceHeap before.storage.heap (.reference top.address) with
    | none =>
      simp [sourceSelectAndAdvance, frameRead, topMemory.childrenRead, buffer, privateBufferValue,
        topMemory.indexRead, indexRead, selected, increment] at run
    | some produced =>
      have equal : produced = after ∧ bindEnvironment env "v" (.integer (label node)) = next := by
        simpa [sourceSelectAndAdvance, frameRead, topMemory.childrenRead, buffer, privateBufferValue,
          topMemory.indexRead, indexRead, selected, increment] using run
      rcases equal with ⟨equalHeap, equalEnv⟩
      subst produced
      have write : stringKeyWrite before.storage.heap (.reference top.address) "idx"
          (.integer (top.frame.index + 1)) = some after := by
        simpa [privateFrameAdvanceHeap, topMemory.indexRead] using increment
      obtain ⟨entries, order, typed⟩ := topMemory.typed
      have frame := stringKeyWrite_roleFrame typed topMemory.owned write
      refine ⟨node, rfl, equalEnv.symm, rfl, frame, ?_, ?_⟩
      · exact ⟨privateStack_advance memory.stack increment,
          privateVisited_afterRoleFrame memory.visited frame (by decide), rfl,
          by simpa [advancedPrivateSlot, advancedHeapHybrid] using memory.buffers⟩
      · intro name different
        rw [← equalEnv]
        simp [bindEnvironment, different]

theorem sourceSelection_candidate_projection [DecidableEq N] {before : HeapHybridState N} {after : Heap}
    {env next : Environment} {layout : ClockLayout N} {window stackAddress visitedAddress : Nat}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {nodes : List N}
    (clock : SourceClockMemory before.storage env layout window before.control.clock)
    (memory : PrivateHybridMemory layout.label stackAddress visitedAddress (top :: rest) before)
    (initialized : top.frame.children = some nodes) (frameRead : env "f" = some (.reference top.address))
    (visitedRead : env "visited" = some (.reference visitedAddress))
    (run : sourceSelectAndAdvance before.storage.heap env = some (after, next)) :
    ∃ node, nodes[top.frame.index]? = some node ∧
      SourceClockMemory ⟨after, before.storage.owners⟩ next layout window before.control.clock ∧
      sourceCandidateFilter after next = some (decide (graphCandidateAllowed
        (advancedHeapHybrid before top rest after).control (advanceHybridFrame top.frame) node)) := by
  obtain ⟨node, selected, nextEnv, increment, frame, privateMemory, locals⟩ :=
    sourceSelectAndAdvance_projection memory initialized frameRead run
  have afterClock := sourceClock_afterPrivateRole clock 0 (by decide) frame
  have nextClock : SourceClockMemory ⟨after, before.storage.owners⟩ next layout window before.control.clock :=
    ⟨afterClock.events, afterClock.ci,
      ⟨(locals "dfs_int" (by decide)).trans clock.bindings.intervals,
       (locals "dfs_revint" (by decide)).trans clock.bindings.reverse,
       (locals "ci" (by decide)).trans clock.bindings.ci,
       (locals "ts" (by decide)).trans clock.bindings.time⟩⟩
  have nextFrame : next "f" = some (.reference (advancedPrivateSlot top).address) :=
    (locals "f" (by decide)).trans frameRead
  have nextChild : next "v" = some (.integer (layout.label node)) := by simp [nextEnv, bindEnvironment]
  have nextVisited := (locals "visited" (by decide)).trans visitedRead
  exact ⟨node, selected, nextClock, sourceCandidateFilter_projection nextClock privateMemory node nextFrame nextChild nextVisited⟩

end LNF.Reducible.DfsD3
