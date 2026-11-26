module

public import LNF.Reducible.SourceDfsPrivateStack

public section

/-! Same-heap source private push/pop and visited.add(u). Literal reads and
    fresh allocations derive current stack/visited/frame/buffer projections.
    Clock values are intentionally not represented by PrivateHybridMemory;
    their complete source/environment coupling is the next finite bridge. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem privateVisited_afterRoleFrame {before : OwnedHeap} {after : Heap} {label : N → Int}
    {address : Nat} {visited : List N} {role : StorageRole}
    (memory : PrivateVisitedMemory before label address visited)
    (frame : RoleHeapFrame before.owners before.heap after role) (different : privateVisitedRole ≠ role) :
    PrivateVisitedMemory ⟨after, before.owners⟩ label address visited := by
  obtain ⟨values, typed, member⟩ := memory.representation
  exact ⟨memory.owned, ⟨values, (frame address _ memory.owned different).trans typed, member⟩⟩

theorem arrayAppend_roleFrame {owners : StorageOwners} {heap after : Heap} {address : Nat}
    {values : List Value} {value : Value} {role : StorageRole}
    (typed : heap address = some (.array values)) (owned : owners address = some role)
    (run : arrayAppend heap (.reference address) value = some after) : RoleHeapFrame owners heap after role := by
  have effect : after = replaceObject heap address (.array (values ++ [value])) := by
    simpa [arrayAppend, typed] using run.symm
  rw [effect]
  exact replaceOwned_roleFrame _ owned

inductive PrivateStackPushRun (before : OwnedHeap) (label : N → Int) (node : N)
    (frameAddress stackAddress : Nat) : OwnedHeap → Prop where
  | push {framed : OwnedHeap} {after : Heap}
      (allocate : allocateOwned before frameAddress privateFrameRole
        (.attributes (privatePendingEntries label node) ["u", "children", "idx", "in_graph_search"]) = some framed)
      (append : arrayAppend framed.heap (.reference stackAddress) (.reference frameAddress) = some after) :
      PrivateStackPushRun before label node frameAddress stackAddress ⟨after, framed.owners⟩

theorem privateStack_push {before after : OwnedHeap} {label : N → Int} {stackAddress frameAddress : Nat}
    {slots : List (PrivateFrameSlot N)} (node : N) (live : StorageLive before)
    (memory : PrivateStackMemory before label stackAddress slots)
    (run : PrivateStackPushRun before label node frameAddress stackAddress after) :
    StorageLive after ∧ PrivateStackMemory after label stackAddress (pendingPrivateSlot node frameAddress :: slots) := by
  cases run with
  | @push framed afterHeap allocate append =>
    have fresh := allocateOwned_fresh allocate
    have framedLive := allocateOwned_live live allocate
    have framedMemory := privateStack_afterFrame memory (privateStorageFrame_allocation live allocate)
    have newFrame := privatePendingFrame_allocate label node frameAddress allocate
    have effect : afterHeap = replaceObject framed.heap stackAddress (.array (privateStackValues slots ++ [.reference frameAddress])) := by
      simpa [arrayAppend, framedMemory.array] using append.symm
    have other := arrayAppend_roleFrame framedMemory.array framedMemory.owned append
    refine ⟨arrayMutation_storageLive framedLive (arrayAppend_mutation _ _ _ _ append), ⟨framedMemory.owned, ?_, ?_, ?_⟩⟩
    · simp [effect, replaceObject, privateStackValues, pendingPrivateSlot]
    · have absent : frameAddress ∉ slots.map (fun slot => slot.address) := by
        intro member
        obtain ⟨slot, inSlots, same⟩ := List.mem_map.mp member
        obtain ⟨entries, order, read⟩ := (memory.frames slot inSlots).typed
        rw [same, fresh] at read
        cases read
      simpa [pendingPrivateSlot] using List.nodup_cons.mpr ⟨absent, memory.unique⟩
    · intro slot member
      rcases List.mem_cons.mp member with equal | old
      · subst slot
        exact privateFrame_afterRoleFrame newFrame other (by decide) (by decide)
      · exact privateFrame_afterRoleFrame (framedMemory.frames slot old) other (by decide) (by decide)

theorem privateStack_pop {before : OwnedHeap} {after : Heap} {label : N → Int} {stackAddress : Nat}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {returned : Value}
    (live : StorageLive before) (memory : PrivateStackMemory before label stackAddress (top :: rest))
    (run : arrayPopLast before.heap (.reference stackAddress) = some (returned, after)) :
    returned = .reference top.address ∧ StorageLive ⟨after, before.owners⟩ ∧
      PrivateStackMemory ⟨after, before.owners⟩ label stackAddress rest ∧
      RoleHeapFrame before.owners before.heap after privateStackRole := by
  have effects : returned = .reference top.address ∧
      after = replaceObject before.heap stackAddress (.array (privateStackValues rest)) := by
    simpa [arrayPopLast, memory.array, privateStackValues] using run.symm
  have other : RoleHeapFrame before.owners before.heap after privateStackRole := by
    rw [effects.2]
    exact replaceOwned_roleFrame _ memory.owned
  refine ⟨effects.1, ?_, ⟨memory.owned, ?_, ?_, ?_⟩, other⟩
  · rw [effects.2]
    exact replaceObject_storageLive _ _ live
  · simp [effects.2, replaceObject]
  · have unique : (top.address :: rest.map (fun slot => slot.address)).Nodup := memory.unique
    exact (List.nodup_cons.mp unique).2
  · intro slot member
    exact privateFrame_afterRoleFrame (memory.frames slot (by simp [member])) other (by decide) (by decide)

structure PrivateHybridMemory (label : N → Int) (stackAddress visitedAddress : Nat)
    (slots : List (PrivateFrameSlot N)) (state : HeapHybridState N) : Prop where
  stack : PrivateStackMemory state.storage label stackAddress slots
  visited : PrivateVisitedMemory state.storage label visitedAddress state.control.visited
  frames : slots.map (fun slot => slot.frame) = state.control.stack
  buffers : slots.map (fun slot => slot.buffer) = state.buffers

theorem privateHybrid_initial {before after : OwnedHeap} (label : N → Int) (node : N)
    (frameAddress stackAddress visitedAddress : Nat) (clock : HybridClock N) (live : StorageLive before)
    (visited : PrivateVisitedMemory before label visitedAddress [])
    (run : PrivateStackInitialRun before label node frameAddress stackAddress after) :
    StorageLive after ∧ PrivateHybridMemory label stackAddress visitedAddress [pendingPrivateSlot node frameAddress]
      (heapHybridInitial after node clock) := by
  obtain ⟨afterLive, stack, frame⟩ := privateStack_initial label node frameAddress stackAddress live run
  exact ⟨afterLive, ⟨stack, privateVisited_afterFrame visited frame, rfl, rfl⟩⟩

theorem privateHybrid_afterFrame {before : HeapHybridState N} {after : OwnedHeap} {label : N → Int}
    {stackAddress visitedAddress : Nat} {slots : List (PrivateFrameSlot N)}
    (memory : PrivateHybridMemory label stackAddress visitedAddress slots before)
    (frame : PrivateStorageFrame before.storage after) :
    PrivateHybridMemory label stackAddress visitedAddress slots ⟨after, before.control, before.buffers⟩ :=
  ⟨privateStack_afterFrame memory.stack frame, privateVisited_afterFrame memory.visited frame, memory.frames, memory.buffers⟩

def privateVisitTop (heap : Heap) (stackAddress visitedAddress : Nat) : Option Heap := do
  let frame ← arrayLastRead heap (.reference stackAddress)
  let node ← stringKeyRead heap frame "u"
  visitedInsert heap (.reference visitedAddress) node

theorem privateHybrid_visit {before : HeapHybridState N} {after : Heap} {label : N → Int}
    {stackAddress visitedAddress : Nat} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (injective : Function.Injective label)
    (memory : PrivateHybridMemory label stackAddress visitedAddress (top :: rest) before)
    (run : privateVisitTop before.storage.heap stackAddress visitedAddress = some after) :
    PrivateHybridMemory label stackAddress visitedAddress (top :: rest)
      ⟨⟨after, before.storage.owners⟩,
        { before.control with visited := top.frame.node :: before.control.visited }, before.buffers⟩ := by
  have topMemory := memory.stack.frames top (by simp)
  have insert : visitedInsert before.storage.heap (.reference visitedAddress) (.integer (label top.frame.node)) = some after := by
    simpa [privateVisitTop, privateStack_topRead memory.stack, topMemory.nodeRead] using run
  obtain ⟨values, typed, _⟩ := memory.visited.representation
  have frame := visitedInsert_roleFrame typed memory.visited.owned insert
  exact ⟨privateStack_afterRoleFrame memory.stack frame (by decide) (by decide) (by decide),
    privateVisited_insert injective memory.visited top.frame.node insert, memory.frames, memory.buffers⟩

theorem privateHybrid_push {before : HeapHybridState N} {after : OwnedHeap} {label : N → Int}
    {stackAddress visitedAddress frameAddress : Nat} {slots : List (PrivateFrameSlot N)} (node : N)
    (live : StorageLive before.storage) (memory : PrivateHybridMemory label stackAddress visitedAddress slots before)
    (run : PrivateStackPushRun before.storage label node frameAddress stackAddress after) :
    StorageLive after ∧ PrivateHybridMemory label stackAddress visitedAddress (pendingPrivateSlot node frameAddress :: slots)
      ⟨after, { before.control with stack := pendingFrame node :: before.control.stack }, none :: before.buffers⟩ := by
  obtain ⟨afterLive, afterStack⟩ := privateStack_push node live memory.stack run
  refine ⟨afterLive, ⟨afterStack, ?_, ?_, ?_⟩⟩
  · cases run with
    | push allocate append =>
      have oldVisited := privateVisited_afterFrame memory.visited (privateStorageFrame_allocation live allocate)
      have oldStack := privateStack_afterFrame memory.stack (privateStorageFrame_allocation live allocate)
      exact privateVisited_afterRoleFrame oldVisited (arrayAppend_roleFrame oldStack.array oldStack.owned append) (by decide)
  · simp [pendingPrivateSlot, memory.frames]
  · simp [pendingPrivateSlot, memory.buffers]

theorem privateHybrid_pop {before : HeapHybridState N} {after : Heap} {label : N → Int}
    {stackAddress visitedAddress : Nat} {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {returned : Value}
    (live : StorageLive before.storage)
    (memory : PrivateHybridMemory label stackAddress visitedAddress (top :: rest) before)
    (run : arrayPopLast before.storage.heap (.reference stackAddress) = some (returned, after)) :
    returned = .reference top.address ∧ StorageLive ⟨after, before.storage.owners⟩ ∧
      PrivateHybridMemory label stackAddress visitedAddress rest
        ⟨⟨after, before.storage.owners⟩, { before.control with stack := rest.map (fun slot => slot.frame) },
          rest.map (fun slot => slot.buffer)⟩ := by
  obtain ⟨returnedValue, afterLive, stack, other⟩ := privateStack_pop live memory.stack run
  exact ⟨returnedValue, afterLive,
    ⟨stack, privateVisited_afterRoleFrame memory.visited other (by decide), rfl, rfl⟩⟩

end LNF.Reducible.DfsD3
