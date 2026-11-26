module

public import LNF.NativeWordFootprint
public import LNF.Reducible.SourceNativeSetReceiverBirth

public section

/-! Actual source event lists derive resize write footprints. Key-only
clean reads and old-slot reads write nothing; rebuild stores stay inside
the computed new table and staging stores inside the receiver header.
The SAME detailed rebuild yields owned memory events and every disjoint
client buffer frame, without assuming a desired post-state/frame. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeSetKeyReadEvents_footprint (heap : NativeWordHeap) (table slots : Nat) (positions : List Nat) (regions : List NativeWordBuffer) :
    NativeMemoryWritesWithin (nativeSetKeyReadEvents heap table slots positions) regions := by
  induction positions with
  | nil => exact nativeMemoryWritesWithin_nil regions
  | cons index rest ih => exact nativeMemoryWritesWithin_cons_read _ _ _ ih

omit [DecidableEq V] in
theorem nativeSetStoreEntry_footprint (dummy table slots index : Nat) (entry : PythonSetProbeEntry V) (inside : index < slots) :
    NativeMemoryWritesWithin (nativeSetStoreEntry_memoryEvents dummy table slots index entry) [nativeSetTableBuffer table slots] := by
  intro event present address writes
  simp only [nativeSetStoreEntry_memoryEvents, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with first | second
  · subst event
    change address = nativeWordAddress (nativeSetTableBuffer table slots) (2 * index) at writes
    rw [writes]
    exact ⟨_, List.mem_cons_self, nativeWordAddress_member _ _ (by change 2 * index < 2 * slots; omega)⟩
  · subst event
    change address = nativeWordAddress (nativeSetTableBuffer table slots) (2 * index + 1) at writes
    rw [writes]
    exact ⟨_, List.mem_cons_self, nativeWordAddress_member _ _ (by change 2 * index + 1 < 2 * slots; omega)⟩

theorem nativeSetResizeStage_write_targets (heap : NativeWordHeap) (object destination slots : Nat) (buffer : NativeWordBuffer)
    (present : buffer ∈ nativeMemoryWriteTargets (nativeSetResizeStage_events heap object destination slots)) :
    buffer = nativeSetHeaderBuffer object ∨ buffer = nativeSetTableBuffer destination slots := by
  by_cases equal : (nativeSetResizeHeaderStart heap object destination slots (object + 16)).getD 0 =
      (nativeSetResizeHeaderStart heap object destination slots (object + 24)).getD 0
  all_goals
    simp [nativeSetResizeStage_events, equal, nativeMemoryWriteTargets, nativeWordPrimitiveWriteTarget] at present
    exact present.elim Or.inr Or.inl

theorem nativeSetResizeStage_footprint (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object destination slots filled used : Nat)
    (filledField : heap (object + 16) = some filled) (usedField : heap (object + 24) = some used)
    (storage : NativeSetStorage allocations object destination slots) :
    NativeMemoryWritesWithin (nativeSetResizeStage_events heap object destination slots) [nativeSetHeaderBuffer object, nativeSetTableBuffer destination slots] := by
  apply nativeMemoryWritesWithin_subviews (nativeOwnedMemoryRun_footprint allocations (nativeSetResizeStage_owned allocations heap object destination slots filled used filledField usedField storage))
  intro buffer present
  rcases nativeSetResizeStage_write_targets heap object destination slots buffer present with header | table
  · subst buffer; exact ⟨_, List.mem_cons_self, nativeWordSubview_refl _⟩
  · subst buffer; exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, nativeWordSubview_refl _⟩

omit [DecidableEq V] in
theorem nativeSetRehashMemoryRun_footprint (allocations : List NativeWordBuffer) (dummy : Nat) (objectValue : Nat → V)
    (source sourceSlots destination tableBits : Nat) {offset : Nat} {todo : List (PythonSetProbeEntry V)} {heap result : NativeWordHeap} {scans slots rounds : Nat}
    (run : NativeSetRehashMemoryRun allocations dummy objectValue source sourceSlots destination tableBits offset todo heap result scans slots rounds) :
    ∃ events, NativeOwnedMemoryRun allocations events heap result ∧ NativeMemoryWritesWithin events [nativeSetTableBuffer destination (2 ^ tableBits)] := by
  induction run with
  | done => exact ⟨[], .done _, nativeMemoryWritesWithin_nil _⟩
  | empty read tail ih | dummy read tail ih =>
    obtain ⟨events, memory, footprint⟩ := ih
    exact ⟨_, .next (.read read) memory, nativeMemoryWritesWithin_cons_read _ _ _ footprint⟩
  | active keyRead hashRead valid inside clean writes tail ih =>
    obtain ⟨events, memory, footprint⟩ := ih
    refine ⟨_, .next (.read keyRead) (.next (.read hashRead) (nativeOwnedMemoryRun_append allocations writes memory)), ?_⟩
    apply nativeMemoryWritesWithin_cons_read
    apply nativeMemoryWritesWithin_cons_read
    exact nativeMemoryWritesWithin_append (nativeMemoryWritesWithin_append (nativeSetKeyReadEvents_footprint _ _ _ _ _)
      (nativeSetStoreEntry_footprint _ _ _ _ _ inside)) footprint

omit [DecidableEq V] in
theorem nativeSetResizeBody_run_footprint (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (dummy : Nat) (objectValue : Nat → V)
    (object original source destination minimum : Nat) (state : SourceSetStoredState V)
    (represented : NativeSetStoredWords heap dummy objectValue object original state)
    (storage : NativeSetStorage allocations object destination (pythonSetAllocationSize minimum).1)
    {result : NativeWordHeap} {scans slots rounds : Nat}
    (run : NativeSetRehashMemoryRun allocations dummy objectValue source state.array.entries.length destination (sourceSetResizeBits minimum) 0 state.array.entries
      (nativeSetResizeStage heap object destination (pythonSetAllocationSize minimum).1) result scans slots rounds) :
    ∃ events, NativeOwnedMemoryRun allocations events heap result ∧
      NativeMemoryWritesWithin events [nativeSetHeaderBuffer object, nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1] := by
  have stage := nativeSetResizeStage_owned allocations heap object destination _ state.metadata.filled state.metadata.used represented.1 represented.2.1 storage
  have stageFootprint := nativeSetResizeStage_footprint allocations heap object destination _ state.metadata.filled state.metadata.used represented.1 represented.2.1 storage
  obtain ⟨events, memory, footprint⟩ := nativeSetRehashMemoryRun_footprint allocations dummy objectValue source state.array.entries.length destination (sourceSetResizeBits minimum) run
  have loopFootprint : NativeMemoryWritesWithin events [nativeSetHeaderBuffer object, nativeSetTableBuffer destination (pythonSetAllocationSize minimum).1] := by
    apply nativeMemoryWritesWithin_subviews footprint
    intro buffer present
    have equal := List.mem_singleton.mp present
    subst buffer
    have power : (pythonSetAllocationSize minimum).1 = 2 ^ sourceSetResizeBits minimum := pythonSetAllocationSize_power minimum
    rw [← power]
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, nativeWordSubview_refl _⟩
  exact ⟨_, nativeOwnedMemoryRun_append allocations stage memory, nativeMemoryWritesWithin_append stageFootprint loopFootprint⟩

end LNF.Reducible
