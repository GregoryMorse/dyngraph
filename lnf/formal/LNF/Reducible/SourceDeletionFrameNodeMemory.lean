module

public import LNF.Reducible.SourceDeletionEntryNilComposition

public section

/-! Reachable deletion frame node values and cursor owners. Actual allocation
    and SAME source non-u writes produce the memory; no AFTER node certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure DeletionFrameNodeMemory (state : OwnedHeap) (frames : List Nat) : Prop where
  cursors : DeletionCursorMemory state frames
  nodes : ∀ frame ∈ frames, ∃ node : Int, stringKeyRead state.heap (.reference frame) "u" = some (.integer node)

theorem deletionFrameNodeMemory_primitives {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionFrameNodeMemory before frames)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) : DeletionFrameNodeMemory after frames := by
  refine ⟨deletionCursorMemory_primitives storage memory.cursors run,?_⟩
  intro frame member
  obtain ⟨entries,order,typed⟩ := memory.cursors.typed frame member
  obtain ⟨node,read⟩ := memory.nodes frame member
  exact ⟨node,by simpa only [stringKeyRead,primitiveHistory_attributeObjects typed run] using read⟩

theorem deletionFrameNodeMemory_subset {state : OwnedHeap} {frames rest : List Nat}
    (memory : DeletionFrameNodeMemory state frames) (included : ∀ frame ∈ rest, frame ∈ frames) : DeletionFrameNodeMemory state rest :=
  ⟨deletionCursorMemory_subset memory.cursors included,fun frame member => memory.nodes frame (included frame member)⟩

theorem deletionFrameNodeMemory_stringWrite {before : OwnedHeap} {after : Heap} {frames : List Nat} {address : Nat} {name : String} {value : Value}
    (memory : DeletionFrameNodeMemory before frames) (notU : name ≠ "u")
    (assigned : name = "iter" → ∀ cursor, value = .reference cursor → before.owners cursor = some (.privateStorage 21))
    (run : stringKeyWrite before.heap (.reference address) name value = some after) : DeletionFrameNodeMemory ⟨after,before.owners⟩ frames := by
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

theorem deletionFrameNodeMemory_noniterWrite {before : OwnedHeap} {after : Heap} {frames : List Nat} {address : Nat} {name : String} {value : Value}
    (memory : DeletionFrameNodeMemory before frames) (notU : name ≠ "u") (notIter : name ≠ "iter")
    (run : stringKeyWrite before.heap (.reference address) name value = some after) : DeletionFrameNodeMemory ⟨after,before.owners⟩ frames :=
  deletionFrameNodeMemory_stringWrite memory notU (fun same => False.elim (notIter same)) run

theorem deletionFrameAllocation_nodeMemory {before after : OwnedHeap} {node : Int} {trigger root : Option Int} {frame : Nat}
    (run : allocateOwned before frame privateFrameRole (deletionFrameObject node trigger root) = some after) : DeletionFrameNodeMemory after [frame] := by
  refine ⟨deletionFrameAllocation_cursorMemory run,?_⟩
  intro address member
  have same : address = frame := by simpa using member
  subst address
  exact ⟨node,by simp [stringKeyRead,(allocateOwned_new_role run).2,deletionFrameObject]⟩

theorem sourceDeletionInitialStack_nodeMemory {before after : OwnedHeap} {tree children intervals reverse graph frame stack : Nat} {node : Int} {trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : DeletionFrameNodeMemory after [frame] := by
  cases run with
  | start allocateFrame allocateStack =>
    exact deletionFrameNodeMemory_primitives (maintainedStorage_allocate storage allocateFrame)
      (deletionFrameAllocation_nodeMemory allocateFrame) (.allocate allocateStack (.done _))

theorem deletionFrameNodeMemory_cons {state : OwnedHeap} {frame : Nat} {frames : List Nat}
    (head : DeletionFrameNodeMemory state [frame]) (tail : DeletionFrameNodeMemory state frames) : DeletionFrameNodeMemory state (frame :: frames) := by
  refine ⟨deletionCursorMemory_cons head.cursors tail.cursors,?_⟩
  intro address member
  rcases List.mem_cons.mp member with same | old
  · subst address
    exact head.nodes frame (by simp)
  · exact tail.nodes address old

end LNF.Reducible.DfsD3
