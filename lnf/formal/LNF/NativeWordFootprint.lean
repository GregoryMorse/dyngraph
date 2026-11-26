module

public import LNF.NativeWordAccess

public section

/-! Exact word-write addresses and derived conservative region footprints
of actual owned memory runs. Read events write nothing; memcpy writes only
its destination. Every changed client word belongs to an executed write,
so arbitrary disjoint live buffers are framed. No final frame is assumed. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeWordPrimitiveWriteTarget : NativeWordPrimitiveEvent → NativeWordBuffer
  | .store buffer _ _ | .memset buffer => buffer
  | .memcpy _ destination => destination

@[expose] def NativeWordPrimitiveWritesAt : NativeWordPrimitiveEvent → Nat → Prop
  | .store buffer index _, address => address = nativeWordAddress buffer index
  | .memset buffer, address => NativeWordMember buffer address
  | .memcpy _ destination, address => NativeWordMember destination address

@[expose] def NativeMemoryWritesAt : NativeOwnedMemoryEvent → Nat → Prop
  | .read _ _ _, _ => False
  | .write event, address => NativeWordPrimitiveWritesAt event address

@[expose] def nativeMemoryWriteTargets (events : List NativeOwnedMemoryEvent) : List NativeWordBuffer :=
  events.filterMap fun event => match event with
    | .read _ _ _ => none
    | .write primitive => some (nativeWordPrimitiveWriteTarget primitive)

@[expose] def NativeMemoryWritesWithin (events : List NativeOwnedMemoryEvent) (regions : List NativeWordBuffer) : Prop :=
  ∀ event, event ∈ events → ∀ address, NativeMemoryWritesAt event address →
    ∃ region, region ∈ regions ∧ NativeWordMember region address

theorem nativeOwnedWordStep_write_member (allocations : List NativeWordBuffer)
    {event : NativeWordPrimitiveEvent} {heap result : NativeWordHeap}
    (step : NativeOwnedWordStep allocations event heap result) (address : Nat) (writes : NativeWordPrimitiveWritesAt event address) :
    NativeWordMember (nativeWordPrimitiveWriteTarget event) address := by
  cases step with
  | store heap buffer index value owned inside =>
    change address = nativeWordAddress buffer index at writes
    rw [writes]
    exact nativeWordAddress_member buffer index inside
  | memset | memcpy => exact writes

theorem nativeOwnedWordStep_outside_frame (allocations : List NativeWordBuffer)
    {event : NativeWordPrimitiveEvent} {heap result : NativeWordHeap}
    (step : NativeOwnedWordStep allocations event heap result) (address : Nat) (outside : ¬ NativeWordPrimitiveWritesAt event address) :
    result address = heap address := by
  cases step <;> simp only [NativeWordPrimitiveWritesAt] at outside
  · exact nativeWordStore_other _ _ _ _ outside
  · simp [nativeWordMemset, outside]
  · simp [nativeWordMemcpy, outside]

theorem nativeMemoryWritesWithin_nil (regions : List NativeWordBuffer) : NativeMemoryWritesWithin [] regions := by
  intro event present
  cases present

theorem nativeMemoryWritesWithin_append {left right : List NativeOwnedMemoryEvent} {regions : List NativeWordBuffer}
    (first : NativeMemoryWritesWithin left regions) (second : NativeMemoryWritesWithin right regions) : NativeMemoryWritesWithin (left ++ right) regions := by
  intro event present address writes
  rcases List.mem_append.mp present with before | after
  · exact first event before address writes
  · exact second event after address writes

theorem nativeMemoryWritesWithin_cons_read (buffer : NativeWordBuffer) (index value : Nat) {events : List NativeOwnedMemoryEvent} {regions : List NativeWordBuffer}
    (tail : NativeMemoryWritesWithin events regions) : NativeMemoryWritesWithin (.read buffer index value :: events) regions := by
  intro event present address writes
  rcases List.mem_cons.mp present with head | rest
  · subst event; cases writes
  · exact tail event rest address writes

theorem nativeOwnedMemoryRun_footprint (allocations : List NativeWordBuffer)
    {events : List NativeOwnedMemoryEvent} {heap result : NativeWordHeap} (run : NativeOwnedMemoryRun allocations events heap result) :
    NativeMemoryWritesWithin events (nativeMemoryWriteTargets events) := by
  induction run with
  | done => exact nativeMemoryWritesWithin_nil _
  | @next event events heap middle result step tail ih =>
    intro actual present address writes
    rcases List.mem_cons.mp present with head | rest
    · subst actual
      cases step with
      | read => cases writes
      | write step =>
        exact ⟨nativeWordPrimitiveWriteTarget _, by simp [nativeMemoryWriteTargets], nativeOwnedWordStep_write_member allocations step address writes⟩
    · obtain ⟨region, member, inside⟩ := ih actual rest address writes
      cases event with
      | read => exact ⟨region, member, inside⟩
      | write => exact ⟨region, List.mem_cons_of_mem _ member, inside⟩

theorem nativeMemoryWritesWithin_subviews {events : List NativeOwnedMemoryEvent} {sources regions : List NativeWordBuffer}
    (within : NativeMemoryWritesWithin events sources)
    (views : ∀ source, source ∈ sources → ∃ region, region ∈ regions ∧ NativeWordSubview source region) : NativeMemoryWritesWithin events regions := by
  intro event present address writes
  obtain ⟨source, member, inside⟩ := within event present address writes
  obtain ⟨region, chosen, subview⟩ := views source member
  exact ⟨region, chosen, nativeWordSubview_member source region subview address inside⟩

theorem nativeOwnedMemoryRun_outside_frame (allocations : List NativeWordBuffer)
    {events : List NativeOwnedMemoryEvent} {heap result : NativeWordHeap} (run : NativeOwnedMemoryRun allocations events heap result)
    (address : Nat) (outside : ∀ event, event ∈ events → ¬ NativeMemoryWritesAt event address) : result address = heap address := by
  induction run with
  | done => rfl
  | @next event events heap middle result step tail ih =>
    have after := ih (fun actual present => outside actual (List.mem_cons_of_mem event present))
    cases step with
    | read => exact after
    | write step => exact after.trans (nativeOwnedWordStep_outside_frame allocations step address (outside _ List.mem_cons_self))

theorem nativeOwnedMemoryRun_disjoint_frame (allocations : List NativeWordBuffer)
    {events : List NativeOwnedMemoryEvent} {heap result : NativeWordHeap} (run : NativeOwnedMemoryRun allocations events heap result)
    (regions : List NativeWordBuffer) (within : NativeMemoryWritesWithin events regions) (kept : NativeWordBuffer)
    (separate : ∀ region, region ∈ regions → NativeWordBuffersDisjoint region kept) (address : Nat) (member : NativeWordMember kept address) :
    result address = heap address := by
  apply nativeOwnedMemoryRun_outside_frame allocations run address
  intro event present writes
  obtain ⟨region, live, written⟩ := within event present address writes
  exact nativeWordBuffersDisjoint_member region kept (separate region live) address written member

end LNF
