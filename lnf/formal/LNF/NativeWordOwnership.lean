module

public import LNF.NativeWordMemory

public section

/-! Live allocation-range provenance and borrowed aligned subviews. This is
the ordinary primitive allocation/stack/layout boundary, not a supplied desired
field/frame result. Subview safety and disjoint native word effects follow.
Malloc/free/destructor/GC implementations and installed ABI remain separate. -/

set_option autoImplicit false
namespace LNF

@[expose] def NativeWordSubview (view owner : NativeWordBuffer) : Prop :=
  ∃ offset, view.base = owner.base + 8 * offset ∧ offset + view.words ≤ owner.words

@[expose] def NativeWordOwns (allocations : List NativeWordBuffer) (view : NativeWordBuffer) : Prop :=
  ∃ owner, owner ∈ allocations ∧ NativeWordSubview view owner

@[expose] def NativeWordAllocationsValid (allocations : List NativeWordBuffer) : Prop :=
  (∀ owner, owner ∈ allocations → NativeWordBufferValid owner) ∧ allocations.Pairwise NativeWordBuffersDisjoint

theorem nativeWordSubview_refl (buffer : NativeWordBuffer) : NativeWordSubview buffer buffer :=
  ⟨0, by simp, by simp⟩

theorem nativeWordSubview_bounds (view owner : NativeWordBuffer) (subview : NativeWordSubview view owner) :
    owner.base ≤ view.base ∧ view.base + 8 * view.words ≤ owner.base + 8 * owner.words := by
  rcases subview with ⟨offset, start, size⟩
  omega

theorem nativeWordSubview_trans (view middle owner : NativeWordBuffer)
    (inner : NativeWordSubview view middle) (outer : NativeWordSubview middle owner) : NativeWordSubview view owner := by
  rcases inner with ⟨innerOffset, innerStart, innerSize⟩
  rcases outer with ⟨outerOffset, outerStart, outerSize⟩
  refine ⟨outerOffset + innerOffset, by omega, by omega⟩

theorem nativeWordSubview_member (view owner : NativeWordBuffer) (subview : NativeWordSubview view owner) (address : Nat)
    (member : NativeWordMember view address) : NativeWordMember owner address := by
  rcases subview with ⟨offset, start, size⟩
  obtain ⟨index, inside, atIndex⟩ := nativeWordMember_index view address member
  have parentIndex : offset + index < owner.words := by omega
  have sameAddress : address = nativeWordAddress owner (offset + index) := by unfold nativeWordAddress at atIndex ⊢; omega
  rw [sameAddress]
  exact nativeWordAddress_member owner _ parentIndex

theorem nativeWordSubview_valid (view owner : NativeWordBuffer) (subview : NativeWordSubview view owner) (valid : NativeWordBufferValid owner) :
    NativeWordBufferValid view := by
  rcases subview with ⟨offset, start, size⟩
  rcases valid with ⟨positive, aligned, bounded⟩
  refine ⟨by omega, ?_, by omega⟩
  rw [start]
  simpa using aligned

theorem nativeWordSubview_disjoint (left right leftOwner rightOwner : NativeWordBuffer)
    (leftSub : NativeWordSubview left leftOwner) (rightSub : NativeWordSubview right rightOwner)
    (disjoint : NativeWordBuffersDisjoint leftOwner rightOwner) : NativeWordBuffersDisjoint left right := by
  have leftBounds := nativeWordSubview_bounds left leftOwner leftSub
  have rightBounds := nativeWordSubview_bounds right rightOwner rightSub
  rcases disjoint with before | after
  · left; omega
  · right; omega

theorem nativeWordOwns_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (view : NativeWordBuffer) (owned : NativeWordOwns allocations view) : NativeWordBufferValid view := by
  obtain ⟨owner, live, subview⟩ := owned
  exact nativeWordSubview_valid view owner subview (valid.1 owner live)

theorem nativeWordOwns_subview (allocations : List NativeWordBuffer) (view owner : NativeWordBuffer)
    (owned : NativeWordOwns allocations owner) (subview : NativeWordSubview view owner) : NativeWordOwns allocations view := by
  obtain ⟨allocation, live, outer⟩ := owned
  exact ⟨allocation, live, nativeWordSubview_trans view owner allocation subview outer⟩

theorem nativeWordAllocationsValid_cons (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (fresh : NativeWordBuffer) (freshValid : NativeWordBufferValid fresh)
    (separate : ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint fresh owner) : NativeWordAllocationsValid (fresh :: allocations) := by
  refine ⟨?_, List.pairwise_cons.mpr ⟨separate, valid.2⟩⟩
  intro owner live
  rcases List.mem_cons.mp live with same | old
  · subst owner; exact freshValid
  · exact valid.1 owner old

theorem nativeWordOwns_cons (allocations : List NativeWordBuffer) (view fresh : NativeWordBuffer) (owned : NativeWordOwns allocations view) :
    NativeWordOwns (fresh :: allocations) view := by
  obtain ⟨owner, live, subview⟩ := owned
  exact ⟨owner, List.mem_cons_of_mem fresh live, subview⟩

theorem nativeWordOwns_fresh (allocations : List NativeWordBuffer) (fresh : NativeWordBuffer) : NativeWordOwns (fresh :: allocations) fresh :=
  ⟨fresh, List.mem_cons_self, nativeWordSubview_refl fresh⟩

inductive NativeOwnedWordStep (allocations : List NativeWordBuffer) : NativeWordPrimitiveEvent → NativeWordHeap → NativeWordHeap → Prop where
  | store (heap : NativeWordHeap) (buffer : NativeWordBuffer) (index value : Nat) : NativeWordOwns allocations buffer → index < buffer.words →
      NativeOwnedWordStep allocations (.store buffer index value) heap (nativeWordStore heap (nativeWordAddress buffer index) value)
  | memset (heap : NativeWordHeap) (buffer : NativeWordBuffer) : NativeWordOwns allocations buffer →
      NativeOwnedWordStep allocations (.memset buffer) heap (nativeWordMemset heap buffer)
  | memcpy (heap : NativeWordHeap) (source destination : NativeWordBuffer) : NativeWordOwns allocations source → NativeWordOwns allocations destination →
      source.words = destination.words → NativeWordBuffersDisjoint source destination →
      NativeOwnedWordStep allocations (.memcpy source destination) heap (nativeWordMemcpy heap source destination)

theorem nativeOwnedWordStep_project (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {event : NativeWordPrimitiveEvent} {heap result : NativeWordHeap} (step : NativeOwnedWordStep allocations event heap result) : NativeWordPrimitiveStep event heap result := by
  cases step with
  | store heap buffer index value owned inside => exact .store heap buffer index value (nativeWordOwns_valid allocations valid buffer owned) inside
  | memset heap buffer owned => exact .memset heap buffer (nativeWordOwns_valid allocations valid buffer owned)
  | memcpy heap source destination sourceOwned destinationOwned sameSize separate =>
    exact .memcpy heap source destination (nativeWordOwns_valid allocations valid source sourceOwned) (nativeWordOwns_valid allocations valid destination destinationOwned) sameSize separate

theorem nativeOwnedWordStep_heap_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {event : NativeWordPrimitiveEvent} {heap result : NativeWordHeap} (step : NativeOwnedWordStep allocations event heap result) (heapValid : NativeWordHeapValid heap) :
    NativeWordHeapValid result := nativeWordPrimitiveStep_valid (nativeOwnedWordStep_project allocations valid step) heapValid

inductive NativeOwnedWordRun (allocations : List NativeWordBuffer) : List NativeWordPrimitiveEvent → NativeWordHeap → NativeWordHeap → Prop where
  | done (heap : NativeWordHeap) : NativeOwnedWordRun allocations [] heap heap
  | next {event : NativeWordPrimitiveEvent} {events : List NativeWordPrimitiveEvent} {heap middle result : NativeWordHeap} :
      NativeOwnedWordStep allocations event heap middle → NativeOwnedWordRun allocations events middle result →
      NativeOwnedWordRun allocations (event :: events) heap result

theorem nativeOwnedWordRun_heap_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {events : List NativeWordPrimitiveEvent} {heap result : NativeWordHeap} (run : NativeOwnedWordRun allocations events heap result)
    (heapValid : NativeWordHeapValid heap) : NativeWordHeapValid result := by
  induction run with
  | done => exact heapValid
  | next step rest ih => exact ih (nativeOwnedWordStep_heap_valid allocations valid step heapValid)

end LNF
