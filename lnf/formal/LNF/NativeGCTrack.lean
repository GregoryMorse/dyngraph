module

public import LNF.NativeGCLayout

public section

/-! Literal GC-track list word body with current generation head supplied by
the execution context. SET_PREV keeps low flag bits; tail=head is allowed.
Debug assertion/context loads, global GC invariant and callbacks stay separate.
Actual owned reads/stores expose the updated prefix before later operations. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeGCTrackHeap (heap : NativeWordHeap) (gcBase head last previous : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore (nativeWordStore (nativeWordStore heap last gcBase)
    (gcBase + 8) ((previous &&& 3) ||| last)) gcBase head) (head + 8) gcBase

@[expose] def nativeGCTrackEvents (gcBase head last previous : Nat) : List NativeOwnedMemoryEvent :=
  [.read (nativeGCPrefixBuffer head) 1 last, .write (.store (nativeGCPrefixBuffer last) 0 gcBase),
    .read (nativeGCPrefixBuffer gcBase) 1 previous, .write (.store (nativeGCPrefixBuffer gcBase) 1 ((previous &&& 3) ||| last)),
    .write (.store (nativeGCPrefixBuffer gcBase) 0 head), .write (.store (nativeGCPrefixBuffer head) 1 gcBase)]

inductive NativeGCTrackRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head : Nat) :
    NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | track (last previous : Nat) : heap gcBase = some 0 → previous &&& 2 = 0 → last % 4 = 0 →
      NativeOwnedWordRead allocations heap (nativeGCPrefixBuffer head) 1 last →
      NativeWordOwns allocations (nativeGCPrefixBuffer last) →
      NativeOwnedWordRead allocations (nativeWordStore heap last gcBase) (nativeGCPrefixBuffer gcBase) 1 previous →
      NativeGCTrackRun allocations heap gcBase head (nativeGCTrackHeap heap gcBase head last previous)
        (nativeGCTrackEvents gcBase head last previous)

theorem nativeGCTrackRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head last previous : Nat)
    (owned : NativeWordOwns allocations (nativeGCPrefixBuffer gcBase)) (headOwned : NativeWordOwns allocations (nativeGCPrefixBuffer head))
    (lastOwned : NativeWordOwns allocations (nativeGCPrefixBuffer last)) (untracked : heap gcBase = some 0)
    (previousWord : heap (gcBase + 8) = some previous) (headWord : heap (head + 8) = some last)
    (notCollecting : previous &&& 2 = 0) (aligned : last % 4 = 0)
    (lastSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer last) (nativeGCPrefixBuffer gcBase)) :
    NativeGCTrackRun allocations heap gcBase head (nativeGCTrackHeap heap gcBase head last previous)
      (nativeGCTrackEvents gcBase head last previous) :=
  .track last previous untracked notCollecting aligned ⟨headOwned, by change 1 < 2; decide, headWord⟩ lastOwned
    ⟨owned, by change 1 < 2; decide,
      (nativeWordStore_frame heap _ _ lastSeparate 0 (by change 0 < 2; decide) gcBase _
        (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans previousWord⟩

theorem nativeGCTrackRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCTrackRun allocations heap gcBase head after events) :
    NativeOwnedMemoryRun allocations events heap after ∧ events.length = 6 := by
  cases run with
  | track last previous untracked notCollecting aligned headRead lastOwned previousRead =>
    exact ⟨.next (.read headRead) (.next (.write (.store heap _ 0 gcBase lastOwned (by change 0 < 2; decide)))
      (.next (.read previousRead) (.next (.write (.store _ _ 1 _ previousRead.owned (by change 1 < 2; decide)))
        (.next (.write (.store _ _ 0 head previousRead.owned (by change 0 < 2; decide)))
          (.next (.write (.store _ _ 1 gcBase headRead.owned (by change 1 < 2; decide))) (.done _)))))), rfl⟩

theorem nativeGCTrackRun_result (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCTrackRun allocations heap gcBase head after events)
    (headBound : head < 2 ^ 64) (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer head) (nativeGCPrefixBuffer gcBase)) :
    ∃ last previous, NativeGCWords after gcBase head (((previous &&& 3) ||| last) % 2 ^ 64) := by
  cases run with
  | track last previous untracked notCollecting aligned headRead lastOwned previousRead =>
    refine ⟨last, previous, ?_, ?_⟩
    · exact (nativeWordStore_frame _ _ _ headSeparate 1 (by change 1 < 2; decide) gcBase gcBase
        (nativeWordAddress_member _ 0 (by change 0 < 2; decide))).trans
        (by simp only [nativeWordStore_self, Nat.mod_eq_of_lt headBound])
    · exact (nativeWordStore_frame _ _ _ headSeparate 1 (by change 1 < 2; decide) gcBase (gcBase + 8)
        (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans
        ((nativeWordStore_other _ gcBase (gcBase + 8) head (by omega)).trans (nativeWordStore_self _ _ _))

theorem nativeGCTrackRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCTrackRun allocations heap gcBase head after events)
    (kept : NativeWordBuffer) (nodeSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer gcBase) kept)
    (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer head) kept)
    (lastSeparate : ∀ last, heap (head + 8) = some last → NativeWordBuffersDisjoint (nativeGCPrefixBuffer last) kept)
    (address : Nat) (member : NativeWordMember kept address) : after address = heap address := by
  cases run with
  | track last previous untracked notCollecting aligned headRead lastOwned previousRead =>
    exact (nativeWordStore_frame _ _ kept headSeparate 1 (by change 1 < 2; decide) gcBase address member).trans
      ((nativeWordStore_frame _ _ kept nodeSeparate 0 (by change 0 < 2; decide) head address member).trans
        ((nativeWordStore_frame _ _ kept nodeSeparate 1 (by change 1 < 2; decide) _ address member).trans
          (nativeWordStore_frame heap _ kept (lastSeparate last headRead.observed) 0 (by change 0 < 2; decide) gcBase address member)))

theorem nativeGCTrackRun_tracked (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase head : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCTrackRun allocations heap gcBase head after events)
    (valid : NativeWordAllocationsValid allocations) (headSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer head) (nativeGCPrefixBuffer gcBase)) :
    after gcBase = some head ∧ 0 < head := by
  have headOwned : NativeWordOwns allocations (nativeGCPrefixBuffer head) := by
    cases run with | track last previous untracked notCollecting aligned headRead => exact headRead.owned
  have bounds := nativeWordOwns_valid allocations valid _ headOwned
  have bounded : head < 2 ^ 64 := by have wide := bounds.2.2; change head + 16 < 2 ^ 64 at wide; omega
  obtain ⟨last, previous, words⟩ := nativeGCTrackRun_result allocations heap gcBase head run bounded headSeparate
  exact ⟨words.1, bounds.1⟩

end LNF
