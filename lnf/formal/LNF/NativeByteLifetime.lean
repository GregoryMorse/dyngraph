module

public import LNF.NativeByteWordBridge
public import LNF.NativeWordAllocation

public section

/-! Whole owner byte initialization/lifetime projection. Invalidating every
byte of the allocation derives the existing aligned word allocation/retirement
effects. None denotes uninitialized/retired client memory, not physical zeroing
by malloc/free. Old owned byte fields and word clients are framed internally. -/

set_option autoImplicit false
namespace LNF

@[expose] def NativeByteAllocationMember (owner : NativeWordBuffer) (address : Nat) : Prop :=
  owner.base ≤ address ∧ address < owner.base + 8 * owner.words

instance nativeByteAllocationMemberDecidable (owner : NativeWordBuffer) (address : Nat) : Decidable (NativeByteAllocationMember owner address) :=
  inferInstanceAs (Decidable (owner.base ≤ address ∧ address < owner.base + 8 * owner.words))

@[expose] def nativeByteInvalidateHeap (heap : NativeByteHeap) (owner : NativeWordBuffer) : NativeByteHeap :=
  fun address => if NativeByteAllocationMember owner address then none else heap address

theorem nativeByteInvalidateHeap_valid (heap : NativeByteHeap) (valid : NativeByteHeapValid heap) (owner : NativeWordBuffer) :
    NativeByteHeapValid (nativeByteInvalidateHeap heap owner) := by
  intro address value found
  unfold nativeByteInvalidateHeap at found
  split at found
  · cases found
  · exact valid address value found

theorem nativeByteInvalidateHeap_projection (heap : NativeByteHeap) (owner : NativeWordBuffer) (aligned : owner.base % 8 = 0) :
    nativeAlignedByteWordHeap (nativeByteInvalidateHeap heap owner) = nativeWordRetireHeap (nativeAlignedByteWordHeap heap) owner := by
  funext address
  by_cases addressAligned : address % 8 = 0
  · rw [nativeAlignedByteWordHeap_at _ address addressAligned]
    by_cases member : NativeWordMember owner address
    · have raw : NativeByteAllocationMember owner address := ⟨member.1, member.2.1⟩
      have first : nativeByteInvalidateHeap heap owner address = none := by simp [nativeByteInvalidateHeap, raw]
      simp only [nativeByteLoadLE, first, Option.bind_none]
      simp [nativeWordRetireHeap, member]
    · have separated : address + 8 ≤ owner.base ∨ owner.base + 8 * owner.words ≤ address := by
        unfold NativeWordMember at member
        omega
      rw [show nativeWordRetireHeap (nativeAlignedByteWordHeap heap) owner address = nativeAlignedByteWordHeap heap address from by simp [nativeWordRetireHeap, member],
        nativeAlignedByteWordHeap_at heap address addressAligned]
      apply nativeByteLoadLE_frame
      intro other lower upper
      have outside : ¬ NativeByteAllocationMember owner other := by unfold NativeByteAllocationMember; omega
      simp [nativeByteInvalidateHeap, outside]
  · have outside : ¬ NativeWordMember owner address := by unfold NativeWordMember; omega
    simp [nativeAlignedByteWordHeap, addressAligned, nativeWordRetireHeap, outside]

theorem nativeByteOwns_cons (allocations : List NativeWordBuffer) (fresh : NativeWordBuffer) (view : NativeByteBuffer)
    (owned : NativeByteOwns allocations view) : NativeByteOwns (fresh :: allocations) view := by
  obtain ⟨owner, live, bounds⟩ := owned
  exact ⟨owner, List.mem_cons_of_mem fresh live, bounds⟩

theorem nativeByteOwns_fresh_disjoint (allocations : List NativeWordBuffer) (fresh : NativeWordBuffer)
    (separate : ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint fresh owner)
    (view : NativeByteBuffer) (owned : NativeByteOwns allocations view) :
    NativeByteBuffersDisjoint ⟨fresh.base, 8 * fresh.words⟩ view := by
  obtain ⟨owner, live, lower, upper⟩ := owned
  have regions := separate owner live
  change fresh.base + 8 * fresh.words ≤ owner.base ∨ owner.base + 8 * owner.words ≤ fresh.base at regions
  change fresh.base + 8 * fresh.words ≤ view.base ∨ view.base + view.bytes ≤ fresh.base
  omega

theorem nativeByteInvalidateHeap_owned_read (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (fresh : NativeWordBuffer)
    (separate : ∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint fresh owner)
    (address width value : Nat) (read : NativeOwnedByteRead allocations heap address width value) :
    NativeOwnedByteRead allocations (nativeByteInvalidateHeap heap fresh) address width value := by
  have regions := nativeByteOwns_fresh_disjoint allocations fresh separate _ read.owned
  change fresh.base + 8 * fresh.words ≤ address ∨ address + width ≤ fresh.base at regions
  refine ⟨read.owned, ?_⟩
  rw [← read.observed]
  apply nativeByteLoadLE_frame
  intro other lower upper
  have outside : ¬ NativeByteAllocationMember fresh other := by unfold NativeByteAllocationMember; omega
  simp [nativeByteInvalidateHeap, outside]

inductive NativeByteAllocateStep : List NativeWordBuffer → NativeByteHeap → NativeWordBuffer → List NativeWordBuffer → NativeByteHeap → Prop where
  | allocate (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (fresh : NativeWordBuffer) : NativeWordBufferValid fresh →
      (∀ owner, owner ∈ allocations → NativeWordBuffersDisjoint fresh owner) →
      NativeByteAllocateStep allocations heap fresh (fresh :: allocations) (nativeByteInvalidateHeap heap fresh)

theorem nativeByteAllocateStep_projection {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {fresh : NativeWordBuffer}
    (step : NativeByteAllocateStep allocations heap fresh afterAllocations after) :
    NativeWordAllocateStep allocations (nativeAlignedByteWordHeap heap) fresh afterAllocations (nativeAlignedByteWordHeap after) := by
  cases step with
  | allocate valid separate =>
    rw [nativeByteInvalidateHeap_projection _ _ valid.2.1]
    exact .allocate _ _ _ valid separate

theorem nativeByteAllocateStep_valid {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {fresh : NativeWordBuffer}
    (step : NativeByteAllocateStep allocations heap fresh afterAllocations after) (valid : NativeWordAllocationsValid allocations) (heapValid : NativeByteHeapValid heap) :
    NativeWordAllocationsValid afterAllocations ∧ NativeByteHeapValid after := by
  cases step with
  | allocate freshValid separate => exact ⟨nativeWordAllocationsValid_cons _ valid _ freshValid separate, nativeByteInvalidateHeap_valid _ heapValid _⟩

theorem nativeByteAllocateStep_old_read {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {fresh : NativeWordBuffer}
    (step : NativeByteAllocateStep allocations heap fresh afterAllocations after) (address width value : Nat)
    (read : NativeOwnedByteRead allocations heap address width value) : NativeOwnedByteRead afterAllocations after address width value := by
  cases step with
  | allocate valid separate =>
    have framed := nativeByteInvalidateHeap_owned_read _ _ _ separate address width value read
    exact ⟨nativeByteOwns_cons _ _ _ framed.owned, framed.observed⟩

inductive NativeByteReleaseStep : List NativeWordBuffer → NativeByteHeap → NativeWordBuffer → List NativeWordBuffer → NativeByteHeap → Prop where
  | release (allocations : List NativeWordBuffer) (heap : NativeByteHeap) (owner : NativeWordBuffer) : owner ∈ allocations →
      NativeByteReleaseStep allocations heap owner (nativeWordRetireAllocations allocations owner) (nativeByteInvalidateHeap heap owner)

theorem nativeByteReleaseStep_projection {allocations afterAllocations : List NativeWordBuffer} {heap after : NativeByteHeap} {owner : NativeWordBuffer}
    (step : NativeByteReleaseStep allocations heap owner afterAllocations after) (valid : NativeWordAllocationsValid allocations) :
    NativeWordReleaseStep allocations (nativeAlignedByteWordHeap heap) owner afterAllocations (nativeAlignedByteWordHeap after) := by
  cases step with
  | release live =>
    rw [nativeByteInvalidateHeap_projection _ _ (valid.1 owner live).2.1]
    exact .release _ _ _ live

end LNF
