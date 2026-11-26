module

public import LNF.NativeWordAccess

public section

/-! Primitive client-allocation lifetime projection. Retiring an actual
owner removes its live lease and invalidates its client words; this does NOT
claim physical free clears memory. Valid disjoint allocations derive retained
view/word frames. Released addresses may later be reused. Allocator metadata,
byte/library/GC/refcount and installed implementation remain separate. -/

set_option autoImplicit false
namespace LNF

instance nativeWordBufferDecidableEq : DecidableEq NativeWordBuffer := fun left right =>
  match left, right with
  | ⟨leftBase, leftWords⟩, ⟨rightBase, rightWords⟩ =>
    if baseEqual : leftBase = rightBase then
      if wordsEqual : leftWords = rightWords then isTrue (by cases baseEqual; cases wordsEqual; rfl)
      else isFalse (by intro equal; cases equal; exact wordsEqual rfl)
    else isFalse (by intro equal; cases equal; exact baseEqual rfl)

@[expose] def nativeWordRetireAllocations (allocations : List NativeWordBuffer) (retired : NativeWordBuffer) : List NativeWordBuffer :=
  allocations.filter fun owner => owner ≠ retired

@[expose] def nativeWordRetireHeap (heap : NativeWordHeap) (retired : NativeWordBuffer) : NativeWordHeap :=
  fun address => if NativeWordMember retired address then none else heap address

theorem nativeWordRetireAllocations_mem (allocations : List NativeWordBuffer) (retired owner : NativeWordBuffer) :
    owner ∈ nativeWordRetireAllocations allocations retired ↔ owner ∈ allocations ∧ owner ≠ retired := by
  simp [nativeWordRetireAllocations]

theorem nativeWordRetireAllocations_valid (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations) (retired : NativeWordBuffer) :
    NativeWordAllocationsValid (nativeWordRetireAllocations allocations retired) := by
  refine ⟨fun owner live => valid.1 owner ((nativeWordRetireAllocations_mem allocations retired owner).mp live).1, ?_⟩
  exact valid.2.filter _

theorem nativeWordAllocationsValid_disjoint (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (left right : NativeWordBuffer) (leftLive : left ∈ allocations) (rightLive : right ∈ allocations) (different : left ≠ right) :
    NativeWordBuffersDisjoint left right := by
  induction allocations with
  | nil => cases leftLive
  | cons owner rest ih =>
    have parts := List.pairwise_cons.mp valid.2
    have restValid : NativeWordAllocationsValid rest := ⟨fun buffer live => valid.1 buffer (List.mem_cons_of_mem owner live), parts.2⟩
    rcases List.mem_cons.mp leftLive with leftHead | leftRest
    · subst left
      rcases List.mem_cons.mp rightLive with rightHead | rightRest
      · exact False.elim (different rightHead.symm)
      · exact parts.1 right rightRest
    · rcases List.mem_cons.mp rightLive with rightHead | rightRest
      · subst right
        exact (parts.1 left leftRest).symm
      · exact ih restValid leftRest rightRest

theorem nativeWordRetireAllocations_owner (allocations : List NativeWordBuffer) (retired owner : NativeWordBuffer)
    (live : owner ∈ allocations) (different : owner ≠ retired) : owner ∈ nativeWordRetireAllocations allocations retired :=
  (nativeWordRetireAllocations_mem allocations retired owner).mpr ⟨live, different⟩

theorem nativeWordRetireAllocations_owns (allocations : List NativeWordBuffer) (retired view : NativeWordBuffer)
    (owned : NativeWordOwns allocations view) (positive : 0 < view.words)
    (separate : NativeWordBuffersDisjoint retired view) : NativeWordOwns (nativeWordRetireAllocations allocations retired) view := by
  obtain ⟨owner, live, subview⟩ := owned
  have different : owner ≠ retired := by
    intro equal
    subst owner
    have inView := nativeWordAddress_member view 0 positive
    have inOwner := nativeWordSubview_member view retired subview _ inView
    exact nativeWordBuffersDisjoint_member retired view separate _ inOwner inView
  exact ⟨owner, nativeWordRetireAllocations_owner allocations retired owner live different, subview⟩

theorem nativeWordRetireAllocations_not_owns (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (retired view : NativeWordBuffer) (retiredLive : retired ∈ allocations) (subview : NativeWordSubview view retired) (positive : 0 < view.words) :
    ¬ NativeWordOwns (nativeWordRetireAllocations allocations retired) view := by
  rintro ⟨owner, live, ownedSubview⟩
  have kept := (nativeWordRetireAllocations_mem allocations retired owner).mp live
  have separate := nativeWordAllocationsValid_disjoint allocations valid retired owner retiredLive kept.1 (Ne.symm kept.2)
  have inView := nativeWordAddress_member view 0 positive
  have inRetired := nativeWordSubview_member view retired subview _ inView
  have inKept := nativeWordSubview_member view owner ownedSubview _ inView
  exact nativeWordBuffersDisjoint_member retired owner separate _ inRetired inKept

theorem nativeWordRetireHeap_at (heap : NativeWordHeap) (retired : NativeWordBuffer) (address : Nat) (member : NativeWordMember retired address) :
    nativeWordRetireHeap heap retired address = none := by simp [nativeWordRetireHeap, member]

theorem nativeWordRetireHeap_frame (heap : NativeWordHeap) (retired kept : NativeWordBuffer) (separate : NativeWordBuffersDisjoint retired kept)
    (address : Nat) (member : NativeWordMember kept address) : nativeWordRetireHeap heap retired address = heap address := by
  simp [nativeWordRetireHeap, nativeWordBuffersDisjoint_member kept retired separate.symm address member]

theorem nativeWordRetireHeap_valid (heap : NativeWordHeap) (valid : NativeWordHeapValid heap) (retired : NativeWordBuffer) :
    NativeWordHeapValid (nativeWordRetireHeap heap retired) := by
  intro address value observed
  unfold nativeWordRetireHeap at observed
  split at observed
  · cases observed
  · exact valid address value observed

theorem nativeWordRetireHeap_live_frame (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeWordHeap) (retired view : NativeWordBuffer) (retiredLive : retired ∈ allocations)
    (kept : NativeWordOwns (nativeWordRetireAllocations allocations retired) view) (address : Nat) (member : NativeWordMember view address) :
    nativeWordRetireHeap heap retired address = heap address := by
  obtain ⟨owner, live, subview⟩ := kept
  have before := (nativeWordRetireAllocations_mem allocations retired owner).mp live
  have separate := nativeWordAllocationsValid_disjoint allocations valid retired owner retiredLive before.1 (Ne.symm before.2)
  exact nativeWordRetireHeap_frame heap retired owner separate address (nativeWordSubview_member view owner subview address member)

inductive NativeWordReleaseStep : List NativeWordBuffer → NativeWordHeap → NativeWordBuffer → List NativeWordBuffer → NativeWordHeap → Prop where
  | release (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (owner : NativeWordBuffer) : owner ∈ allocations →
      NativeWordReleaseStep allocations heap owner (nativeWordRetireAllocations allocations owner) (nativeWordRetireHeap heap owner)

theorem nativeWordReleaseStep_valid {allocations resultAllocations : List NativeWordBuffer} {heap resultHeap : NativeWordHeap} {owner : NativeWordBuffer}
    (step : NativeWordReleaseStep allocations heap owner resultAllocations resultHeap) (valid : NativeWordAllocationsValid allocations)
    (heapValid : NativeWordHeapValid heap) : NativeWordAllocationsValid resultAllocations ∧ NativeWordHeapValid resultHeap := by
  cases step
  exact ⟨nativeWordRetireAllocations_valid _ valid _, nativeWordRetireHeap_valid _ heapValid _⟩

end LNF
