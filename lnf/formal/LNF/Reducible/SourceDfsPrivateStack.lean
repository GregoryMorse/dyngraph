module

public import LNF.Reducible.SourceDfsPrivateFrames

public section

/-! Actual stack references and current frame dictionaries. Head is Python's
    last element. Fresh literal dictionaries construct unique frame references;
    updating the current frame preserves each lower dictionary and buffer. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def privateStackValues (slots : List (PrivateFrameSlot N)) : List Value :=
  (slots.map (fun slot => Value.reference slot.address)).reverse

@[expose] def arrayLastRead (heap : Heap) (receiver : Value) : Option Value :=
  match receiver with
  | .reference address =>
    match heap address with
    | some (.array values) => values.reverse.head?
    | _ => none
  | _ => none

structure PrivateStackMemory (state : OwnedHeap) (label : N → Int) (address : Nat)
    (slots : List (PrivateFrameSlot N)) : Prop where
  owned : state.owners address = some privateStackRole
  array : state.heap address = some (.array (privateStackValues slots))
  unique : (slots.map (fun slot => slot.address)).Nodup
  frames : ∀ slot ∈ slots, PrivateFrameMemory state label slot

theorem privateStorageFrame_trans {before middle after : OwnedHeap}
    (first : PrivateStorageFrame before middle) (last : PrivateStorageFrame middle after) :
    PrivateStorageFrame before after := by
  intro address token owned
  have one := first address token owned
  have two := last address token (one.2.trans owned)
  exact ⟨two.1.trans one.1, two.2.trans one.2⟩

theorem privateStack_afterFrame {before after : OwnedHeap} {label : N → Int} {address : Nat}
    {slots : List (PrivateFrameSlot N)} (memory : PrivateStackMemory before label address slots)
    (frame : PrivateStorageFrame before after) : PrivateStackMemory after label address slots := by
  have same := frame address 2 memory.owned
  exact ⟨same.2.trans memory.owned, same.1.trans memory.array, memory.unique,
    fun slot member => privateFrame_afterFrame (memory.frames slot member) frame⟩

theorem privateStack_afterRoleFrame {before : OwnedHeap} {after : Heap} {label : N → Int} {address : Nat}
    {slots : List (PrivateFrameSlot N)} {role : StorageRole} (memory : PrivateStackMemory before label address slots)
    (frame : RoleHeapFrame before.owners before.heap after role)
    (stackDifferent : privateStackRole ≠ role) (frameDifferent : privateFrameRole ≠ role)
    (bufferDifferent : privateBufferRole ≠ role) : PrivateStackMemory ⟨after, before.owners⟩ label address slots := by
  exact ⟨memory.owned, (frame address _ memory.owned stackDifferent).trans memory.array, memory.unique,
    fun slot member => privateFrame_afterRoleFrame (memory.frames slot member) frame frameDifferent bufferDifferent⟩

theorem privateStack_topRead {state : OwnedHeap} {label : N → Int} {address : Nat}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : PrivateStackMemory state label address (top :: rest)) :
    arrayLastRead state.heap (.reference address) = some (.reference top.address) := by
  simp [arrayLastRead, memory.array, privateStackValues]

theorem privateStack_length {state : OwnedHeap} {label : N → Int} {address : Nat}
    {slots : List (PrivateFrameSlot N)} (memory : PrivateStackMemory state label address slots) :
    (privateStackValues slots).length = slots.length := by simp [privateStackValues]

theorem privateFrame_pending_iff {state : OwnedHeap} {label : N → Int} {slot : PrivateFrameSlot N}
    (memory : PrivateFrameMemory state label slot) :
    stringKeyRead state.heap (.reference slot.address) "children" = some .none ↔ slot.frame.children = none := by
  rw [memory.childrenRead]
  have generic : ∀ children buffer, PrivateBufferMemory state label children buffer →
      (privateBufferValue buffer = .none ↔ children = none) := by
    intro children buffer view
    cases view with
    | pending => simp [privateBufferValue]
    | initialized => simp [privateBufferValue]
  simpa only [Option.some.injEq] using generic _ _ memory.bufferView

theorem privateBuffer_fromChildCopy {before after : OwnedHeap} {tree : Value} {node : Int}
    {label : N → Int} {address : Nat} {nodes : List N}
    (run : HeapChildCopyRun before tree node 1 address (encodeNodes label nodes) after) :
    PrivateBufferMemory after label (some nodes) (some address) := by
  cases run with
  | copy read allocate =>
    obtain ⟨owned, heap⟩ := allocateOwned_new_role allocate
    exact .initialized heap owned

inductive PrivateStackInitialRun (before : OwnedHeap) (label : N → Int) (node : N)
    (frameAddress stackAddress : Nat) : OwnedHeap → Prop where
  | start {framed after : OwnedHeap}
      (frame : allocateOwned before frameAddress privateFrameRole
        (.attributes (privatePendingEntries label node) ["u", "children", "idx", "in_graph_search"]) = some framed)
      (stack : allocateOwned framed stackAddress privateStackRole (.array [.reference frameAddress]) = some after) :
      PrivateStackInitialRun before label node frameAddress stackAddress after

theorem privateStack_initial {before after : OwnedHeap} (label : N → Int) (node : N) (frameAddress stackAddress : Nat)
    (live : StorageLive before) (run : PrivateStackInitialRun before label node frameAddress stackAddress after) :
    StorageLive after ∧ PrivateStackMemory after label stackAddress [pendingPrivateSlot node frameAddress] ∧
      PrivateStorageFrame before after := by
  cases run with
  | start frame stack =>
    have framedLive := allocateOwned_live live frame
    have frameMemory := privatePendingFrame_allocate label node frameAddress frame
    have beforeFrame := privateStorageFrame_allocation live frame
    have afterFrame := privateStorageFrame_allocation framedLive stack
    obtain ⟨owned, heap⟩ := allocateOwned_new_role stack
    refine ⟨allocateOwned_live framedLive stack, ⟨owned, ?_, by simp, ?_⟩,
      privateStorageFrame_trans beforeFrame afterFrame⟩
    · simpa [privateStackValues, pendingPrivateSlot] using heap
    · intro slot member
      simp only [List.mem_singleton] at member
      subst slot
      exact privateFrame_afterFrame frameMemory afterFrame

theorem privateFrame_afterStringOther {before : OwnedHeap} {after : Heap} {label : N → Int}
    {slot : PrivateFrameSlot N} {mutated : Nat} {entries : String → Option Value} {order : List String}
    {key : String} {value : Value} (memory : PrivateFrameMemory before label slot)
    (typed : before.heap mutated = some (.attributes entries order))
    (owned : before.owners mutated = some privateFrameRole)
    (different : slot.address ≠ mutated)
    (run : stringKeyWrite before.heap (.reference mutated) key value = some after) :
    PrivateFrameMemory ⟨after, before.owners⟩ label slot := by
  have same := stringKeyWrite_other typed run different
  obtain ⟨fields, keys, dictionary⟩ := memory.typed
  exact ⟨⟨fields, keys, same.trans dictionary⟩,
    by simpa only [stringKeyRead, same] using memory.nodeRead,
    by simpa only [stringKeyRead, same] using memory.childrenRead,
    by simpa only [stringKeyRead, same] using memory.indexRead,
    by simpa only [stringKeyRead, same] using memory.graphRead, memory.owned,
    privateBuffer_afterRoleFrame memory.bufferView (stringKeyWrite_roleFrame typed owned run) (by decide)⟩

private theorem privateStack_writeTop {before : OwnedHeap} {after : Heap} {label : N → Int} {address : Nat}
    {top next : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} {key : String} {value : Value}
    (memory : PrivateStackMemory before label address (top :: rest)) (sameAddress : next.address = top.address)
    (nextMemory : PrivateFrameMemory ⟨after, before.owners⟩ label next)
    (run : stringKeyWrite before.heap (.reference top.address) key value = some after) :
    PrivateStackMemory ⟨after, before.owners⟩ label address (next :: rest) := by
  have topMemory := memory.frames top (by simp)
  obtain ⟨entries, order, typed⟩ := topMemory.typed
  have clock := stringKeyWrite_roleFrame typed topMemory.owned run
  refine ⟨memory.owned, ?_, ?_, ?_⟩
  · have stackFrame := clock address privateStackRole memory.owned (by decide)
    simpa [privateStackValues, sameAddress] using stackFrame.trans memory.array
  · simpa [sameAddress] using memory.unique
  · intro slot member
    rcases List.mem_cons.mp member with equal | lower
    · subst slot
      exact nextMemory
    · have different : slot.address ≠ top.address := by
        intro same
        have unique : (top.address :: rest.map (fun slot => slot.address)).Nodup := memory.unique
        have notMember := (List.nodup_cons.mp unique).1
        exact notMember (List.mem_map.mpr ⟨slot, lower, same⟩)
      exact privateFrame_afterStringOther (memory.frames slot (by simp [lower])) typed topMemory.owned different run

@[expose] def privateFrameAdvanceHeap (heap : Heap) (receiver : Value) : Option Heap := do
  let previous ← stringKeyRead heap receiver "idx"
  match previous with
  | .integer index => stringKeyWrite heap receiver "idx" (.integer (index + 1))
  | _ => none

theorem privateStack_advance {before : OwnedHeap} {after : Heap} {label : N → Int} {address : Nat}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)}
    (memory : PrivateStackMemory before label address (top :: rest))
    (run : privateFrameAdvanceHeap before.heap (.reference top.address) = some after) :
    PrivateStackMemory ⟨after, before.owners⟩ label address (advancedPrivateSlot top :: rest) := by
  have topMemory := memory.frames top (by simp)
  have write : stringKeyWrite before.heap (.reference top.address) "idx" (.integer (top.frame.index + 1)) = some after := by
    simpa [privateFrameAdvanceHeap, topMemory.indexRead] using run
  exact privateStack_writeTop memory rfl (privateFrame_advance topMemory write) write

theorem privateStack_graph {before : OwnedHeap} {after : Heap} {label : N → Int} {address : Nat}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} (graph : Bool)
    (memory : PrivateStackMemory before label address (top :: rest))
    (run : stringKeyWrite before.heap (.reference top.address) "in_graph_search" (.boolean graph) = some after) :
    PrivateStackMemory ⟨after, before.owners⟩ label address (graphPrivateSlot top graph :: rest) :=
  privateStack_writeTop memory rfl (privateFrame_graph (memory.frames top (by simp)) graph run) run

theorem privateStack_initialize {before : OwnedHeap} {after : Heap} {label : N → Int} {address : Nat}
    {top : PrivateFrameSlot N} {rest : List (PrivateFrameSlot N)} (nodes : List N) (bufferAddress : Nat)
    (memory : PrivateStackMemory before label address (top :: rest))
    (buffer : PrivateBufferMemory before label (some nodes) (some bufferAddress))
    (run : stringKeyWrite before.heap (.reference top.address) "children" (.reference bufferAddress) = some after) :
    PrivateStackMemory ⟨after, before.owners⟩ label address (initializedPrivateSlot top nodes bufferAddress :: rest) :=
  privateStack_writeTop memory rfl (privateFrame_initialize (memory.frames top (by simp)) nodes bufferAddress buffer run) run

end LNF.Reducible.DfsD3
