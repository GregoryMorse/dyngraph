module

public import LNF.NativeGCTrack

public section

/-! Public UnTrack reads current tracking state; an untracked node is unchanged.
Tracked unlink reads current prev/next and preserves next-prev flag bits, then
zeros next and keeps only FINALIZED in node-prev. Neighbors may be the SAME
generation head. Physical initialized ranges derive every intermediate read. -/

set_option autoImplicit false
namespace LNF

@[expose] def nativeGCPreviousAddress (previous : Nat) : Nat := previous &&& (2 ^ 64 - 4)

@[expose] def nativeGCUntrackHeap (heap : NativeWordHeap) (gcBase next previous nextPrevious : Nat) : NativeWordHeap :=
  nativeWordStore (nativeWordStore (nativeWordStore (nativeWordStore heap (nativeGCPreviousAddress previous) next)
    (next + 8) ((nextPrevious &&& 3) ||| nativeGCPreviousAddress previous)) gcBase 0) (gcBase + 8) (previous &&& 1)

@[expose] def nativeGCUntrackEvents (gcBase next previous nextPrevious : Nat) : List NativeOwnedMemoryEvent :=
  [.read (nativeGCPrefixBuffer gcBase) 0 next, .read (nativeGCPrefixBuffer gcBase) 1 previous,
    .read (nativeGCPrefixBuffer gcBase) 0 next, .write (.store (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) 0 next),
    .read (nativeGCPrefixBuffer next) 1 nextPrevious,
    .write (.store (nativeGCPrefixBuffer next) 1 ((nextPrevious &&& 3) ||| nativeGCPreviousAddress previous)),
    .write (.store (nativeGCPrefixBuffer gcBase) 0 0), .read (nativeGCPrefixBuffer gcBase) 1 previous,
    .write (.store (nativeGCPrefixBuffer gcBase) 1 (previous &&& 1))]

inductive NativeGCUntrackRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase : Nat) :
    NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | untracked : NativeOwnedWordRead allocations heap (nativeGCPrefixBuffer gcBase) 0 0 →
      NativeGCUntrackRun allocations heap gcBase heap [.read (nativeGCPrefixBuffer gcBase) 0 0]
  | tracked (next previous nextPrevious : Nat) : next ≠ 0 →
      NativeOwnedWordRead allocations heap (nativeGCPrefixBuffer gcBase) 0 next →
      NativeOwnedWordRead allocations heap (nativeGCPrefixBuffer gcBase) 1 previous →
      NativeWordOwns allocations (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) →
      NativeOwnedWordRead allocations (nativeWordStore heap (nativeGCPreviousAddress previous) next) (nativeGCPrefixBuffer next) 1 nextPrevious →
      NativeOwnedWordRead allocations
        (nativeWordStore (nativeWordStore (nativeWordStore heap (nativeGCPreviousAddress previous) next)
          (next + 8) ((nextPrevious &&& 3) ||| nativeGCPreviousAddress previous)) gcBase 0)
        (nativeGCPrefixBuffer gcBase) 1 previous →
      NativeGCUntrackRun allocations heap gcBase (nativeGCUntrackHeap heap gcBase next previous nextPrevious)
        (nativeGCUntrackEvents gcBase next previous nextPrevious)

theorem nativeGCUntrackRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase next previous : Nat)
    (owned : NativeWordOwns allocations (nativeGCPrefixBuffer gcBase)) (words : NativeGCWords heap gcBase next previous)
    (neighbors : next ≠ 0 → ∃ nextPrevious,
      NativeWordOwns allocations (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) ∧
      NativeWordOwns allocations (nativeGCPrefixBuffer next) ∧ heap (next + 8) = some nextPrevious ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) (nativeGCPrefixBuffer gcBase) ∧
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer next) (nativeGCPrefixBuffer gcBase) ∧
      (nativeGCPreviousAddress previous = next ∨
        NativeWordBuffersDisjoint (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) (nativeGCPrefixBuffer next))) :
    ∃ after events, NativeGCUntrackRun allocations heap gcBase after events := by
  have nextRead : NativeOwnedWordRead allocations heap (nativeGCPrefixBuffer gcBase) 0 next :=
    ⟨owned, by change 0 < 2; decide, words.1⟩
  by_cases detached : next = 0
  · subst next
    exact ⟨heap, _, .untracked nextRead⟩
  · obtain ⟨nextPrevious, previousOwned, nextOwned, nextWord, previousSeparate, nextSeparate, neighborRanges⟩ := neighbors detached
    have nextPreviousRead : NativeOwnedWordRead allocations (nativeWordStore heap (nativeGCPreviousAddress previous) next) (nativeGCPrefixBuffer next) 1 nextPrevious := by
      refine ⟨nextOwned, by change 1 < 2; decide, ?_⟩
      rcases neighborRanges with same | separated
      · exact (nativeWordStore_other heap _ (next + 8) next (by omega)).trans nextWord
      · exact (nativeWordStore_frame heap _ _ separated 0 (by change 0 < 2; decide) next _
          (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans nextWord
    have previousRead : NativeOwnedWordRead allocations
        (nativeWordStore (nativeWordStore (nativeWordStore heap (nativeGCPreviousAddress previous) next)
          (next + 8) ((nextPrevious &&& 3) ||| nativeGCPreviousAddress previous)) gcBase 0)
        (nativeGCPrefixBuffer gcBase) 1 previous := by
      refine ⟨owned, by change 1 < 2; decide, ?_⟩
      exact (nativeWordStore_other _ gcBase (gcBase + 8) 0 (by omega)).trans
        ((nativeWordStore_frame _ _ _ nextSeparate 1 (by change 1 < 2; decide) _ _
          (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans
          ((nativeWordStore_frame heap _ _ previousSeparate 0 (by change 0 < 2; decide) next _
            (nativeWordAddress_member _ 1 (by change 1 < 2; decide))).trans words.2))
    exact ⟨_, _, .tracked next previous nextPrevious detached nextRead ⟨owned, by change 1 < 2; decide, words.2⟩
      previousOwned nextPreviousRead previousRead⟩

theorem nativeGCUntrackRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCUntrackRun allocations heap gcBase after events) :
    NativeOwnedMemoryRun allocations events heap after ∧ (events.length = 1 ∨ events.length = 9) := by
  cases run with
  | untracked read => exact ⟨.next (.read read) (.done _), Or.inl rfl⟩
  | tracked next previous nextPrevious tracked nextRead previousRead previousOwned nextPreviousRead finalPreviousRead =>
    refine ⟨?_, Or.inr rfl⟩
    refine .next (.read nextRead) (.next (.read previousRead) (.next (.read nextRead) ?_))
    refine .next (.write (.store heap _ 0 next previousOwned (by change 0 < 2; decide))) (.next (.read nextPreviousRead) ?_)
    refine .next (.write (.store _ _ 1 _ nextPreviousRead.owned (by change 1 < 2; decide))) ?_
    refine .next (.write (.store _ _ 0 0 nextRead.owned (by change 0 < 2; decide))) (.next (.read finalPreviousRead) ?_)
    exact .next (.write (.store _ _ 1 _ nextRead.owned (by change 1 < 2; decide))) (.done _)

theorem nativeGCUntrackRun_result (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCUntrackRun allocations heap gcBase after events) :
    after gcBase = some 0 := by
  cases run with
  | untracked read => exact read.observed
  | tracked => exact (nativeWordStore_other _ (gcBase + 8) gcBase _ (by omega)).trans (by simp [nativeWordStore_self])

theorem nativeGCUntrackRun_frame (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (gcBase : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} (run : NativeGCUntrackRun allocations heap gcBase after events)
    (kept : NativeWordBuffer) (nodeSeparate : NativeWordBuffersDisjoint (nativeGCPrefixBuffer gcBase) kept)
    (neighbors : ∀ next previous, NativeGCWords heap gcBase next previous → next ≠ 0 →
      NativeWordBuffersDisjoint (nativeGCPrefixBuffer (nativeGCPreviousAddress previous)) kept ∧
        NativeWordBuffersDisjoint (nativeGCPrefixBuffer next) kept)
    (address : Nat) (member : NativeWordMember kept address) : after address = heap address := by
  cases run with
  | untracked => rfl
  | tracked next previous nextPrevious tracked nextRead previousRead previousOwned nextPreviousRead finalPreviousRead =>
    have regions := neighbors next previous ⟨nextRead.observed, previousRead.observed⟩ tracked
    exact (nativeWordStore_frame _ _ kept nodeSeparate 1 (by change 1 < 2; decide) _ address member).trans
      ((nativeWordStore_frame _ _ kept nodeSeparate 0 (by change 0 < 2; decide) 0 address member).trans
        ((nativeWordStore_frame _ _ kept regions.2 1 (by change 1 < 2; decide) _ address member).trans
          (nativeWordStore_frame heap _ kept regions.1 0 (by change 0 < 2; decide) next address member)))

end LNF
