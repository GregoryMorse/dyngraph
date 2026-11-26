module

public import LNF.NativeByteLibraryRangeFrame
public import LNF.NativeWordFootprint

public section

/-! Actual word write footprints bound every byte written by their SAME
library payload. Uninitialized padding need not be read or assumed initialized.
Bulk destinations are retained with their complete original extents. -/

set_option autoImplicit false
namespace LNF

def NativeByteLibraryWritesAt : NativeByteLibraryMemoryEvent → Nat → Prop
  | .scalar (.read _ _ _), _ => False
  | .scalar (.store address width _), byte => address ≤ byte ∧ byte < address + width
  | .memset buffer, byte => NativeByteAllocationMember buffer byte
  | .memcpy _ destination, byte => NativeByteAllocationMember destination byte

def NativeByteMemoryWritesWithin (events : List NativeByteLibraryMemoryEvent) (regions : List NativeWordBuffer) : Prop :=
  ∀ event, event ∈ events → ∀ byte, NativeByteLibraryWritesAt event byte →
    ∃ region, region ∈ regions ∧ NativeByteAllocationMember region byte

theorem nativeWordMember_byte_extent (buffer : NativeWordBuffer) (address : Nat) (member : NativeWordMember buffer address) :
    address + 8 ≤ buffer.base + 8 * buffer.words := by
  obtain ⟨index, inside, atIndex⟩ := nativeWordMember_index buffer address member
  unfold nativeWordAddress at atIndex
  omega

theorem nativeByteAllocationMember_cover_word (buffer : NativeWordBuffer) (byte : Nat)
    (member : NativeByteAllocationMember buffer byte) :
    ∃ address, NativeWordMember buffer address ∧ address ≤ byte ∧ byte < address + 8 := by
  have division := Nat.mod_add_div (byte - buffer.base) 8
  have remainder := Nat.mod_lt (byte - buffer.base) (by decide : 0 < 8)
  have inside : (byte - buffer.base) / 8 < buffer.words := by
    unfold NativeByteAllocationMember at member
    omega
  refine ⟨nativeWordAddress buffer ((byte - buffer.base) / 8), nativeWordAddress_member buffer _ inside, ?_⟩
  unfold nativeWordAddress NativeByteAllocationMember at *
  omega

theorem nativeMemoryWritesWithin_bytes {events : List NativeOwnedMemoryEvent} {regions : List NativeWordBuffer}
    (footprint : NativeMemoryWritesWithin events regions) :
    NativeByteMemoryWritesWithin (events.map nativeWordMemoryEventBytes) regions := by
  intro event present byte writes
  obtain ⟨source, sourcePresent, encoded⟩ := List.mem_map.mp present
  subst event
  have cover (address : Nat) (wordWrite : NativeMemoryWritesAt source address)
      (lower : address ≤ byte) (upper : byte < address + 8) :
      ∃ region, region ∈ regions ∧ NativeByteAllocationMember region byte := by
    obtain ⟨region, regionPresent, member⟩ := footprint source sourcePresent address wordWrite
    have extent := nativeWordMember_byte_extent region address member
    exact ⟨region, regionPresent, Nat.le_trans member.1 lower, by omega⟩
  cases source with
  | read => cases writes
  | write primitive =>
    cases primitive with
    | store buffer index value => exact cover (nativeWordAddress buffer index) rfl writes.1 writes.2
    | memset buffer =>
      obtain ⟨address, member, lower, upper⟩ := nativeByteAllocationMember_cover_word buffer byte writes
      exact cover address member lower upper
    | memcpy source destination =>
      obtain ⟨address, member, lower, upper⟩ := nativeByteAllocationMember_cover_word destination byte writes
      exact cover address member lower upper

theorem nativeOwnedByteLibraryStep_outside_frame (allocations : List NativeWordBuffer)
    {event : NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap}
    (step : NativeOwnedByteLibraryStep allocations event heap after) (byte : Nat)
    (outside : ¬ NativeByteLibraryWritesAt event byte) : after byte = heap byte := by
  cases step with
  | scalar actual =>
    cases actual with
    | read => rfl
    | store heap address width value owned =>
      exact nativeByteStoreLE_outside heap address width value byte (by
        change ¬ (address ≤ byte ∧ byte < address + width) at outside
        omega)
  | memset => simp only [NativeByteLibraryWritesAt] at outside; simp only [nativeByteMemsetHeap, outside, ite_false]
  | memcpy => simp only [NativeByteLibraryWritesAt] at outside; simp only [nativeByteMemcpyHeap, outside, ite_false]

theorem nativeOwnedByteLibraryRun_outside_frame (allocations : List NativeWordBuffer)
    {events : List NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap}
    (run : NativeOwnedByteLibraryRun allocations events heap after) (byte : Nat)
    (outside : ∀ event, event ∈ events → ¬ NativeByteLibraryWritesAt event byte) : after byte = heap byte := by
  induction run with
  | done => rfl
  | next step rest ih =>
    exact (ih (by intro event present; exact outside event (List.mem_cons_of_mem _ present))).trans
      (nativeOwnedByteLibraryStep_outside_frame allocations step byte (outside _ List.mem_cons_self))

theorem nativeOwnedByteLibraryRun_footprint_frame (allocations : List NativeWordBuffer)
    {events : List NativeByteLibraryMemoryEvent} {heap after : NativeByteHeap}
    (run : NativeOwnedByteLibraryRun allocations events heap after) (regions : List NativeWordBuffer)
    (footprint : NativeByteMemoryWritesWithin events regions) (kept : NativeByteBuffer)
    (separate : ∀ region, region ∈ regions → NativeByteBuffersDisjoint ⟨region.base, 8 * region.words⟩ kept) :
    ∀ byte, kept.base ≤ byte → byte < kept.base + kept.bytes → after byte = heap byte := by
  intro byte lower upper
  apply nativeOwnedByteLibraryRun_outside_frame allocations run byte
  intro event present written
  obtain ⟨region, regionPresent, member⟩ := footprint event present byte written
  have disjoint := separate region regionPresent
  change region.base + 8 * region.words ≤ kept.base ∨ kept.base + kept.bytes ≤ region.base at disjoint
  unfold NativeByteAllocationMember at member
  omega

theorem nativeOwnedMemoryRun_library_bytes_frames (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    {events : List NativeOwnedMemoryEvent} {wordHeap after : NativeWordHeap}
    (run : NativeOwnedMemoryRun allocations events wordHeap after) (regions : List NativeWordBuffer)
    (footprint : NativeMemoryWritesWithin events regions) (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeOwnedByteLibraryRun allocations (events.map nativeWordMemoryEventBytes) heap afterHeap ∧
      ∀ kept, (∀ region, region ∈ regions → NativeByteBuffersDisjoint ⟨region.base, 8 * region.words⟩ kept) →
        ∀ byte, kept.base ≤ byte → byte < kept.base + kept.bytes → afterHeap byte = heap byte := by
  obtain ⟨afterHeap, afterMatching, actual⟩ := nativeOwnedMemoryRun_library_bytes allocations valid run heap matching
  exact ⟨afterHeap, afterMatching, actual, fun kept separate =>
    nativeOwnedByteLibraryRun_footprint_frame allocations actual regions (nativeMemoryWritesWithin_bytes footprint) kept separate⟩

end LNF
