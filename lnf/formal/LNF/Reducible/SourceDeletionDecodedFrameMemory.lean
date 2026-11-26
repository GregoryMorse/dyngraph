module

public import LNF.Reducible.SourceDeletionCursorDecoding

public section

/-! Reachable semantic deletion frame labels and cursor owners. Actual allocation
    and SAME source non-u writes produce the memory; no AFTER node certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u} {label : N → Int}

structure DeletionDecodedFrameMemory (state : OwnedHeap) (label : N → Int) (frames : List Nat) : Prop where
  cursors : DeletionCursorMemory state frames
  nodes : ∀ frame ∈ frames, ∃ node : N, stringKeyRead state.heap (.reference frame) "u" = some (.integer (label node))

theorem deletionFrameDecodedMemory_primitives {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionDecodedFrameMemory before label frames)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) : DeletionDecodedFrameMemory after label frames := by
  refine ⟨deletionCursorMemory_primitives storage memory.cursors run,?_⟩
  intro frame member
  obtain ⟨entries,order,typed⟩ := memory.cursors.typed frame member
  obtain ⟨node,read⟩ := memory.nodes frame member
  exact ⟨node,by simpa only [stringKeyRead,primitiveHistory_attributeObjects typed run] using read⟩

theorem deletionFrameDecodedMemory_subset {state : OwnedHeap} {frames rest : List Nat}
    (memory : DeletionDecodedFrameMemory state label frames) (included : ∀ frame ∈ rest, frame ∈ frames) : DeletionDecodedFrameMemory state label rest :=
  ⟨deletionCursorMemory_subset memory.cursors included,fun frame member => memory.nodes frame (included frame member)⟩

theorem deletionFrameDecodedMemory_stringWrite {before : OwnedHeap} {after : Heap} {frames : List Nat} {address : Nat} {name : String} {value : Value}
    (memory : DeletionDecodedFrameMemory before label frames) (notU : name ≠ "u")
    (assigned : name = "iter" → ∀ cursor, value = .reference cursor → before.owners cursor = some (.privateStorage 21))
    (run : stringKeyWrite before.heap (.reference address) name value = some after) : DeletionDecodedFrameMemory ⟨after,before.owners⟩ label frames := by
  refine ⟨deletionCursorMemory_stringWrite memory.cursors assigned run,?_⟩
  obtain ⟨entries,order,typed⟩ := stringKeyWrite_beforeType run
  intro frame member
  obtain ⟨node,read⟩ := memory.nodes frame member
  refine ⟨node,?_⟩
  by_cases same : frame = address
  · subst frame
    rw [stringKeyWrite_at typed run "u"]
    simpa [stringKeyRead,typed,Ne.symm notU] using read
  · simpa only [stringKeyRead,stringKeyWrite_other typed run same] using read

theorem deletionFrameDecodedMemory_noniterWrite {before : OwnedHeap} {after : Heap} {frames : List Nat} {address : Nat} {name : String} {value : Value}
    (memory : DeletionDecodedFrameMemory before label frames) (notU : name ≠ "u") (notIter : name ≠ "iter")
    (run : stringKeyWrite before.heap (.reference address) name value = some after) : DeletionDecodedFrameMemory ⟨after,before.owners⟩ label frames :=
  deletionFrameDecodedMemory_stringWrite memory notU (fun same => False.elim (notIter same)) run

theorem deletionFrameAllocation_decodedMemory {before after : OwnedHeap} {node : N} {trigger root : Option Int} {frame : Nat}
    (run : allocateOwned before frame privateFrameRole (deletionFrameObject (label node) trigger root) = some after) : DeletionDecodedFrameMemory after label [frame] := by
  refine ⟨deletionFrameAllocation_cursorMemory run,?_⟩
  intro address member
  have same : address = frame := by simpa using member
  subst address
  exact ⟨node,by simp [stringKeyRead,(allocateOwned_new_role run).2,deletionFrameObject]⟩

theorem sourceDeletionInitialStack_decodedMemory {before after : OwnedHeap} {tree children intervals reverse graph frame stack : Nat} {node : N} {trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionInitialStackRun (label node) trigger root before frame stack after) : DeletionDecodedFrameMemory after label [frame] := by
  cases run with
  | start allocateFrame allocateStack =>
    exact deletionFrameDecodedMemory_primitives (maintainedStorage_allocate storage allocateFrame)
      (deletionFrameAllocation_decodedMemory allocateFrame) (.allocate allocateStack (.done _))

theorem deletionFrameDecodedMemory_cons {state : OwnedHeap} {frame : Nat} {frames : List Nat}
    (head : DeletionDecodedFrameMemory state label [frame]) (tail : DeletionDecodedFrameMemory state label frames) : DeletionDecodedFrameMemory state label (frame :: frames) := by
  refine ⟨deletionCursorMemory_cons head.cursors tail.cursors,?_⟩
  intro address member
  rcases List.mem_cons.mp member with same | old
  · subst address
    exact head.nodes frame (by simp)
  · exact tail.nodes address old


theorem deletionDecodedFrameMemory_integerFormat {state : OwnedHeap} {frames : List Nat}
    (memory : DeletionDecodedFrameMemory state label frames) : DeletionFrameNodeMemory state frames := by
  refine ⟨memory.cursors,?_⟩
  intro frame member
  obtain ⟨node,read⟩ := memory.nodes frame member
  exact ⟨label node,read⟩

end LNF.Reducible.DfsD3
