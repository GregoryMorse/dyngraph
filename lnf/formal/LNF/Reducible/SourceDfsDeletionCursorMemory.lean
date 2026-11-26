module

public import LNF.Reducible.SourceDfsSnapshotDeletionTree

public section

/-! Reachable deletion frame/cursor metadata. Actual initial frame iter=None,
    source iterator allocation and literal iter stores construct this invariant.
    Primitive histories preserve attribute objects, not saved array payloads. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure DeletionCursorMemory (state : OwnedHeap) (frames : List Nat) : Prop where
  owned : DeletionFramesOwned state frames
  typed : ∀ frame ∈ frames, ∃ entries order, state.heap frame = some (.attributes entries order)
  iterators : ∀ frame ∈ frames, ∀ cursor, stringKeyRead state.heap (.reference frame) "iter" = some (.reference cursor) →
    state.owners cursor = some (.privateStorage 21)

theorem primitiveHistory_attributeObjects {before after : OwnedHeap} {tree children intervals reverse graph address : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes entries order))
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | allocate head tail ih =>
    have frame := allocateOwned_existingObjects head _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | childStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | intervalStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | array head tail ih =>
    have frame := arrayMutation_attributes _ _ head _ _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | set head tail ih =>
    have frame := setMutation_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphStore head tail ih =>
    have frame := graphCellStore_attributeFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | graphDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | childDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | intervalDelete head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherWrite dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryWrite_dictionaryMutation head)
    exact (ih (frame.trans typed)).trans frame
  | otherDelete dictionary owned allowed head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryDelete_mutation head)
    exact (ih (frame.trans typed)).trans frame


theorem deletionCursorMemory_primitives {before after : OwnedHeap} {tree children intervals reverse graph : Nat} {frames : List Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (memory : DeletionCursorMemory before frames)
    (run : MaintainedBackendHistory tree children intervals reverse graph before after) : DeletionCursorMemory after frames := by
  have owners := maintainedHistory_oldOwners storage run
  refine ⟨fun frame member => owners _ _ (memory.owned frame member), ?_, ?_⟩
  · intro frame member
    obtain ⟨entries, order, typed⟩ := memory.typed frame member
    exact ⟨entries, order, (primitiveHistory_attributeObjects typed run).trans typed⟩
  · intro frame member cursor read
    obtain ⟨entries, order, typed⟩ := memory.typed frame member
    have oldRead : stringKeyRead before.heap (.reference frame) "iter" = some (.reference cursor) := by
      simpa only [stringKeyRead, primitiveHistory_attributeObjects typed run] using read
    exact owners _ _ (memory.iterators frame member cursor oldRead)

theorem deletionCursorMemory_subset {state : OwnedHeap} {frames rest : List Nat}
    (memory : DeletionCursorMemory state frames) (included : ∀ frame ∈ rest, frame ∈ frames) : DeletionCursorMemory state rest :=
  ⟨fun frame member => memory.owned frame (included frame member),
    fun frame member => memory.typed frame (included frame member),
    fun frame member => memory.iterators frame (included frame member)⟩

theorem deletionCursorMemory_stringWrite {before : OwnedHeap} {after : Heap} {frames : List Nat} {address : Nat} {name : String} {value : Value}
    (memory : DeletionCursorMemory before frames)
    (assigned : name = "iter" → ∀ cursor, value = .reference cursor → before.owners cursor = some (.privateStorage 21))
    (run : stringKeyWrite before.heap (.reference address) name value = some after) : DeletionCursorMemory ⟨after, before.owners⟩ frames := by
  obtain ⟨entries, order, typed⟩ := stringKeyWrite_beforeType run
  refine ⟨memory.owned, ?_, ?_⟩
  · intro frame member
    by_cases same : frame = address
    · subst frame
      refine ⟨(fun current => if current = name then some value else entries current),
        (if entries name = none then order ++ [name] else order), ?_⟩
      rw [stringKeyWrite_result typed run]
      exact replaceObject_at _ _ _
    · obtain ⟨fields, keys, oldTyped⟩ := memory.typed frame member
      exact ⟨fields, keys, (stringKeyWrite_other typed run same).trans oldTyped⟩
  · intro frame member cursor read
    by_cases same : frame = address
    · subst frame
      have actual := stringKeyWrite_at typed run "iter"
      rw [actual] at read
      by_cases selected : name = "iter"
      · subst name
        have reference : value = .reference cursor := Option.some.inj (by simpa using read)
        exact assigned rfl cursor reference
      · have oldRead : stringKeyRead before.heap (.reference address) "iter" = some (.reference cursor) := by
          simpa [stringKeyRead, typed, Ne.symm selected] using read
        exact memory.iterators address member cursor oldRead
    · have oldRead : stringKeyRead before.heap (.reference frame) "iter" = some (.reference cursor) := by
        simpa only [stringKeyRead, stringKeyWrite_other typed run same] using read
      exact memory.iterators frame member cursor oldRead

theorem deletionCursorMemory_noniterWrite {before : OwnedHeap} {after : Heap} {frames : List Nat} {address : Nat} {name : String} {value : Value}
    (memory : DeletionCursorMemory before frames) (different : name ≠ "iter")
    (run : stringKeyWrite before.heap (.reference address) name value = some after) : DeletionCursorMemory ⟨after, before.owners⟩ frames :=
  deletionCursorMemory_stringWrite memory (fun same => False.elim (different same)) run

theorem deletionFrameAllocation_cursorMemory {before after : OwnedHeap} {node : Int} {trigger root : Option Int} {frame : Nat}
    (run : allocateOwned before frame privateFrameRole (deletionFrameObject node trigger root) = some after) : DeletionCursorMemory after [frame] := by
  have object := allocateOwned_new_role run
  refine ⟨fun address member => ?_, fun address member => ?_, ?_⟩
  · have same : address = frame := by simpa using member
    subst address; exact object.1
  · have same : address = frame := by simpa using member
    subst address; exact ⟨_, _, object.2⟩
  · intro address member cursor read
    have same : address = frame := by simpa using member
    subst address
    simp [stringKeyRead, object.2, deletionFrameObject] at read

theorem sourceDeletionInitialStack_cursorMemory {before after : OwnedHeap} {tree children intervals reverse graph frame stack : Nat}
    {node : Int} {trigger root : Option Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (run : SourceDeletionInitialStackRun node trigger root before frame stack after) : DeletionCursorMemory after [frame] := by
  cases run with
  | start allocateFrame allocateStack =>
    exact deletionCursorMemory_primitives (maintainedStorage_allocate storage allocateFrame)
      (deletionFrameAllocation_cursorMemory allocateFrame) (.allocate allocateStack (.done _))

theorem sourceDeletionIteratorCreate_cursorOwner {before after : OwnedHeap} {tree graph reverse vc : Nat} {node : Int} {candidates : Bool} {cursor : Value}
    (run : SourceDeletionIteratorCreateRun candidates tree graph reverse vc node before cursor after) :
    ∃ address, cursor = .reference address ∧ after.owners address = some (.privateStorage 21) := by
  cases run with
  | native source typed allocate => exact ⟨_, rfl, (allocateOwned_new_role allocate).1⟩
  | reverseKeys source typed allocate => exact ⟨_, rfl, (allocateOwned_new_role allocate).1⟩

end LNF.Reducible.DfsD3
