module

public import LNF.Reducible.SourceDfsPrivatePrimitives

public section

/-! Concrete private frame fields and owned buffers. Initial literal source
    dictionaries and every actual key write construct their views. Current
    snapshot content is a decoded BEFORE buffer read; no correct after frame
    or path certificate is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

structure PrivateFrameSlot (N : Type u) where
  frame : HybridFrame N
  address : Nat
  buffer : Option Nat

@[expose] def privateBufferValue : Option Nat → Value
  | none => .none
  | some address => .reference address

inductive PrivateBufferMemory (state : OwnedHeap) (label : N → Int) : Option (List N) → Option Nat → Prop where
  | pending : PrivateBufferMemory state label none none
  | initialized {nodes : List N} {address : Nat}
      (array : state.heap address = some (.array (encodeNodes label nodes)))
      (owned : state.owners address = some privateBufferRole) :
      PrivateBufferMemory state label (some nodes) (some address)

structure PrivateFrameMemory (state : OwnedHeap) (label : N → Int) (slot : PrivateFrameSlot N) : Prop where
  typed : ∃ entries order, state.heap slot.address = some (.attributes entries order)
  nodeRead : stringKeyRead state.heap (.reference slot.address) "u" = some (.integer (label slot.frame.node))
  childrenRead : stringKeyRead state.heap (.reference slot.address) "children" = some (privateBufferValue slot.buffer)
  indexRead : stringKeyRead state.heap (.reference slot.address) "idx" = some (.integer slot.frame.index)
  graphRead : stringKeyRead state.heap (.reference slot.address) "in_graph_search" = some (.boolean slot.frame.graph)
  owned : state.owners slot.address = some privateFrameRole
  bufferView : PrivateBufferMemory state label slot.frame.children slot.buffer

@[expose] def PrivateStorageFrame (before after : OwnedHeap) : Prop :=
  ∀ address token, before.owners address = some (.privateStorage token) →
    after.heap address = before.heap address ∧ after.owners address = before.owners address

theorem privateStorageFrame_allocation {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (run : allocateOwned before address role object = some after) :
    PrivateStorageFrame before after := by
  intro location token owned
  exact allocateOwned_old_frame live owned run

theorem privateStorageFrame_tree {before : OwnedHeap} {after : Heap}
    (frame : ClockStorageFrame before.owners before.heap after) : PrivateStorageFrame before ⟨after, before.owners⟩ := by
  intro address token owned
  exact ⟨frame address (.privateStorage token) owned rfl, rfl⟩

theorem privateBuffer_afterFrame {before after : OwnedHeap} {label : N → Int} {children : Option (List N)} {buffer : Option Nat}
    (memory : PrivateBufferMemory before label children buffer) (frame : PrivateStorageFrame before after) :
    PrivateBufferMemory after label children buffer := by
  cases memory with
  | pending => exact .pending
  | initialized array owned =>
    have same := frame _ 1 owned
    exact .initialized (same.1.trans array) (same.2.trans owned)

theorem privateFrame_afterFrame {before after : OwnedHeap} {label : N → Int} {slot : PrivateFrameSlot N}
    (memory : PrivateFrameMemory before label slot) (frame : PrivateStorageFrame before after) :
    PrivateFrameMemory after label slot := by
  have same := frame slot.address 0 memory.owned
  obtain ⟨entries, order, typed⟩ := memory.typed
  exact ⟨⟨entries, order, same.1.trans typed⟩,
    by simpa only [stringKeyRead, same.1] using memory.nodeRead,
    by simpa only [stringKeyRead, same.1] using memory.childrenRead,
    by simpa only [stringKeyRead, same.1] using memory.indexRead,
    by simpa only [stringKeyRead, same.1] using memory.graphRead,
    same.2.trans memory.owned, privateBuffer_afterFrame memory.bufferView frame⟩

theorem privateBuffer_afterRoleFrame {before : OwnedHeap} {after : Heap} {label : N → Int}
    {children : Option (List N)} {buffer : Option Nat} {role : StorageRole}
    (memory : PrivateBufferMemory before label children buffer)
    (frame : RoleHeapFrame before.owners before.heap after role) (different : privateBufferRole ≠ role) :
    PrivateBufferMemory ⟨after, before.owners⟩ label children buffer := by
  cases memory with
  | pending => exact .pending
  | initialized array owned => exact .initialized ((frame _ _ owned different).trans array) owned

theorem privateFrame_afterRoleFrame {before : OwnedHeap} {after : Heap} {label : N → Int}
    {slot : PrivateFrameSlot N} {role : StorageRole} (memory : PrivateFrameMemory before label slot)
    (frame : RoleHeapFrame before.owners before.heap after role)
    (differentFrame : privateFrameRole ≠ role) (differentBuffer : privateBufferRole ≠ role) :
    PrivateFrameMemory ⟨after, before.owners⟩ label slot := by
  have same := frame slot.address privateFrameRole memory.owned differentFrame
  obtain ⟨entries, order, typed⟩ := memory.typed
  exact ⟨⟨entries, order, same.trans typed⟩,
    by simpa only [stringKeyRead, same] using memory.nodeRead,
    by simpa only [stringKeyRead, same] using memory.childrenRead,
    by simpa only [stringKeyRead, same] using memory.indexRead,
    by simpa only [stringKeyRead, same] using memory.graphRead,
    memory.owned, privateBuffer_afterRoleFrame memory.bufferView frame differentBuffer⟩

@[expose] def privatePendingEntries (label : N → Int) (node : N) : String → Option Value := fun key =>
  if key = "u" then some (.integer (label node)) else
  if key = "children" then some .none else
  if key = "idx" then some (.integer 0) else
  if key = "in_graph_search" then some (.boolean false) else none

@[expose] def pendingPrivateSlot (node : N) (address : Nat) : PrivateFrameSlot N := ⟨pendingFrame node, address, none⟩

theorem privatePendingFrame_allocate {before after : OwnedHeap} (label : N → Int) (node : N) (address : Nat)
    (run : allocateOwned before address privateFrameRole
      (.attributes (privatePendingEntries label node) ["u", "children", "idx", "in_graph_search"]) = some after) :
    PrivateFrameMemory after label (pendingPrivateSlot node address) := by
  obtain ⟨owned, heap⟩ := allocateOwned_new_role run
  refine ⟨⟨_, _, heap⟩, ?_, ?_, ?_, ?_, owned, .pending⟩ <;>
    simp [stringKeyRead, pendingPrivateSlot, pendingFrame, heap, privatePendingEntries, privateBufferValue]

@[expose] def advancedPrivateSlot (slot : PrivateFrameSlot N) : PrivateFrameSlot N :=
  { slot with frame := advanceHybridFrame slot.frame }

@[expose] def graphPrivateSlot (slot : PrivateFrameSlot N) (graph : Bool) : PrivateFrameSlot N :=
  { slot with frame := { slot.frame with graph := graph } }

@[expose] def initializedPrivateSlot (slot : PrivateFrameSlot N) (nodes : List N) (address : Nat) : PrivateFrameSlot N :=
  { slot with frame := { slot.frame with children := some nodes }, buffer := some address }

theorem privateFrame_advance {before : OwnedHeap} {after : Heap} {label : N → Int} {slot : PrivateFrameSlot N}
    (memory : PrivateFrameMemory before label slot)
    (run : stringKeyWrite before.heap (.reference slot.address) "idx" (.integer (slot.frame.index + 1)) = some after) :
    PrivateFrameMemory ⟨after, before.owners⟩ label (advancedPrivateSlot slot) := by
  obtain ⟨entries, order, typed⟩ := memory.typed
  have node := memory.nodeRead; have children := memory.childrenRead; have graph := memory.graphRead
  simp only [stringKeyRead, typed] at node children graph
  have effect := stringKeyWrite_result typed run
  refine ⟨?_, ?_, ?_, ?_, ?_, memory.owned, ?_⟩
  · change ∃ fields keys, after slot.address = some (.attributes fields keys)
    rw [effect]
    exact ⟨_, _, replaceObject_at _ _ _⟩
  · simpa [advancedPrivateSlot, advanceHybridFrame, node] using stringKeyWrite_at typed run "u"
  · simpa [advancedPrivateSlot, children] using stringKeyWrite_at typed run "children"
  · simpa [advancedPrivateSlot, advanceHybridFrame] using stringKeyWrite_at typed run "idx"
  · simpa [advancedPrivateSlot, advanceHybridFrame, graph] using stringKeyWrite_at typed run "in_graph_search"
  · exact privateBuffer_afterRoleFrame memory.bufferView (stringKeyWrite_roleFrame typed memory.owned run) (by decide)

theorem privateFrame_graph {before : OwnedHeap} {after : Heap} {label : N → Int} {slot : PrivateFrameSlot N}
    (memory : PrivateFrameMemory before label slot) (graph : Bool)
    (run : stringKeyWrite before.heap (.reference slot.address) "in_graph_search" (.boolean graph) = some after) :
    PrivateFrameMemory ⟨after, before.owners⟩ label (graphPrivateSlot slot graph) := by
  obtain ⟨entries, order, typed⟩ := memory.typed
  have node := memory.nodeRead; have children := memory.childrenRead; have index := memory.indexRead
  simp only [stringKeyRead, typed] at node children index
  have effect := stringKeyWrite_result typed run
  refine ⟨?_, ?_, ?_, ?_, ?_, memory.owned, ?_⟩
  · change ∃ fields keys, after slot.address = some (.attributes fields keys)
    rw [effect]
    exact ⟨_, _, replaceObject_at _ _ _⟩
  · simpa [graphPrivateSlot, node] using stringKeyWrite_at typed run "u"
  · simpa [graphPrivateSlot, children] using stringKeyWrite_at typed run "children"
  · simpa [graphPrivateSlot, index] using stringKeyWrite_at typed run "idx"
  · simpa [graphPrivateSlot] using stringKeyWrite_at typed run "in_graph_search"
  · exact privateBuffer_afterRoleFrame memory.bufferView (stringKeyWrite_roleFrame typed memory.owned run) (by decide)

theorem privateFrame_initialize {before : OwnedHeap} {after : Heap} {label : N → Int} {slot : PrivateFrameSlot N}
    (memory : PrivateFrameMemory before label slot) (nodes : List N) (address : Nat)
    (buffer : PrivateBufferMemory before label (some nodes) (some address))
    (run : stringKeyWrite before.heap (.reference slot.address) "children" (.reference address) = some after) :
    PrivateFrameMemory ⟨after, before.owners⟩ label (initializedPrivateSlot slot nodes address) := by
  obtain ⟨entries, order, typed⟩ := memory.typed
  have node := memory.nodeRead; have index := memory.indexRead; have graph := memory.graphRead
  simp only [stringKeyRead, typed] at node index graph
  have effect := stringKeyWrite_result typed run
  refine ⟨?_, ?_, ?_, ?_, ?_, memory.owned, ?_⟩
  · change ∃ fields keys, after slot.address = some (.attributes fields keys)
    rw [effect]
    exact ⟨_, _, replaceObject_at _ _ _⟩
  · simpa [initializedPrivateSlot, node] using stringKeyWrite_at typed run "u"
  · simpa [initializedPrivateSlot, privateBufferValue] using stringKeyWrite_at typed run "children"
  · simpa [initializedPrivateSlot, index] using stringKeyWrite_at typed run "idx"
  · simpa [initializedPrivateSlot, graph] using stringKeyWrite_at typed run "in_graph_search"
  · exact privateBuffer_afterRoleFrame buffer (stringKeyWrite_roleFrame typed memory.owned run) (by decide)

structure PrivateVisitedMemory (state : OwnedHeap) (label : N → Int) (address : Nat) (visited : List N) : Prop where
  owned : state.owners address = some privateVisitedRole
  representation : ∃ values, state.heap address = some (.set values) ∧
    ∀ node, .integer (label node) ∈ values ↔ node ∈ visited

theorem privateVisited_allocate {before after : OwnedHeap} (label : N → Int) (address : Nat)
    (run : allocateOwned before address privateVisitedRole (.set []) = some after) :
    PrivateVisitedMemory after label address [] := by
  obtain ⟨owned, heap⟩ := allocateOwned_new_role run
  exact ⟨owned, ⟨[], heap, by simp⟩⟩

theorem privateVisited_afterFrame {before after : OwnedHeap} {label : N → Int} {address : Nat} {visited : List N}
    (memory : PrivateVisitedMemory before label address visited) (frame : PrivateStorageFrame before after) :
    PrivateVisitedMemory after label address visited := by
  obtain ⟨values, typed, member⟩ := memory.representation
  have same := frame address 3 memory.owned
  exact ⟨same.2.trans memory.owned, ⟨values, same.1.trans typed, member⟩⟩

theorem privateVisited_insert {before : OwnedHeap} {after : Heap} {label : N → Int} {address : Nat} {visited : List N}
    (injective : Function.Injective label) (memory : PrivateVisitedMemory before label address visited) (node : N)
    (run : visitedInsert before.heap (.reference address) (.integer (label node)) = some after) :
    PrivateVisitedMemory ⟨after, before.owners⟩ label address (node :: visited) := by
  obtain ⟨values, typed, member⟩ := memory.representation
  have effect := visitedInsert_result typed run
  refine ⟨memory.owned, ?_⟩
  by_cases present : Value.integer (label node) ∈ values
  · have already : node ∈ visited := (member node).mp present
    refine ⟨values, by simpa [effect, present] using typed, ?_⟩
    intro current
    rw [member current]
    constructor
    · exact List.mem_cons_of_mem node
    · intro currentMember
      rcases List.mem_cons.mp currentMember with equal | old
      · simpa [equal] using already
      · exact old
  · refine ⟨.integer (label node) :: values, by simp [effect, present, replaceObject], ?_⟩
    intro current
    have integerEqual : Value.integer (label current) = .integer (label node) ↔ current = node :=
      ⟨fun equal => injective (Value.integer.inj equal), fun equal => congrArg (Value.integer ∘ label) equal⟩
    simp only [List.mem_cons, integerEqual, member current]

end LNF.Reducible.DfsD3
