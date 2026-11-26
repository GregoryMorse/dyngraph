module

public import LNF.Reducible.SourceNativeSetProbeGate

public section

/-! SAME loaded entry determines identity/short-circuit exact-Unicode type
reads and temporary startkey acquisition. Both-Unicode stops before its fast
comparison; rich comparison stops after actual INCREF. Neither pending body
is replaced by an equality/no-op callback. Symbol/ABI binding stays explicit. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

inductive NativeSetProbeEntryPrefixOutcome where
  | unused
  | next
  | found
  | unicodePending
  | comparePending

def nativeSetProbeEntryNeedsTypes (cached pointer queryHash identity : Nat) : Prop :=
  cached = queryHash ∧ ¬ (cached = 0 ∧ pointer = 0) ∧ pointer ≠ identity

def nativeSetProbeEntryPrefixOutcome (cached pointer queryHash identity unicodeType keyType queryType : Nat) : NativeSetProbeEntryPrefixOutcome :=
  if cached = 0 ∧ pointer = 0 then .unused
  else if cached ≠ queryHash then .next
  else if pointer = identity then .found
  else if keyType = unicodeType ∧ queryType = unicodeType then .unicodePending else .comparePending

structure NativeSetProbeEntryPrefixFields (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (object table slots index queryHash cached pointer identity dummy unicodeType keyType queryType count : Nat) : Prop where
  hashRead : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index + 1) cached
  keyRead : NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) pointer
  active : cached = queryHash → ¬ (cached = 0 ∧ pointer = 0) → pointer ≠ dummy
  typeRead : nativeSetProbeEntryNeedsTypes cached pointer queryHash identity → NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer pointer) 1 keyType
  queryTypeRead : nativeSetProbeEntryNeedsTypes cached pointer queryHash identity → keyType = unicodeType → NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer identity) 1 queryType
  tableRead : nativeSetProbeEntryNeedsTypes cached pointer queryHash identity → (keyType ≠ unicodeType ∨ queryType ≠ unicodeType) → NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 table
  countWord : nativeSetProbeEntryNeedsTypes cached pointer queryHash identity → (keyType ≠ unicodeType ∨ queryType ≠ unicodeType) → heap pointer = some count ∧ 0 < count ∧ count + 1 < 2 ^ 63

inductive NativeSetProbeEntryPrefixRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (object table slots index queryHash identity dummy unicodeType count : Nat) :
    NativeSetProbeEntryPrefixOutcome → Option Nat → NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | unused {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .unused none events →
      NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .unused none heap events
  | next {events : List NativeOwnedMemoryEvent} :
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .next none events →
      NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .next none heap events
  | identity {events : List NativeOwnedMemoryEvent} : identity ≠ dummy →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some identity) events →
      NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .found (some identity) heap events
  | nonUnicode {pointer keyType : Nat} {after : NativeWordHeap} {tests acquireEvents : List NativeOwnedMemoryEvent} :
      pointer ≠ identity → pointer ≠ dummy → keyType ≠ unicodeType →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some pointer) tests →
      NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer pointer) 1 keyType →
      NativeSetCompareAcquireRun allocations heap object pointer table count after acquireEvents →
      NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .comparePending (some pointer) after
        (tests ++ .read (nativeObjectHeaderBuffer pointer) 1 keyType :: acquireEvents)
  | queryOther {pointer queryType : Nat} {after : NativeWordHeap} {tests acquireEvents : List NativeOwnedMemoryEvent} :
      pointer ≠ identity → pointer ≠ dummy → queryType ≠ unicodeType →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some pointer) tests →
      NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer pointer) 1 unicodeType →
      NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer identity) 1 queryType →
      NativeSetCompareAcquireRun allocations heap object pointer table count after acquireEvents →
      NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .comparePending (some pointer) after
        (tests ++ [.read (nativeObjectHeaderBuffer pointer) 1 unicodeType, .read (nativeObjectHeaderBuffer identity) 1 queryType] ++ acquireEvents)
  | unicodeBoth {pointer : Nat} {tests : List NativeOwnedMemoryEvent} : pointer ≠ identity → pointer ≠ dummy →
      NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some pointer) tests →
      NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer pointer) 1 unicodeType →
      NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer identity) 1 unicodeType →
      NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .unicodePending (some pointer) heap
        (tests ++ [.read (nativeObjectHeaderBuffer pointer) 1 unicodeType, .read (nativeObjectHeaderBuffer identity) 1 unicodeType])

theorem nativeSetProbeEntryPrefixRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (object table slots index queryHash cached pointer identity dummy unicodeType keyType queryType count : Nat)
    (fields : NativeSetProbeEntryPrefixFields allocations heap object table slots index queryHash cached pointer identity dummy unicodeType keyType queryType count) :
    ∃ after events, NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count
      (nativeSetProbeEntryPrefixOutcome cached pointer queryHash identity unicodeType keyType queryType) (nativeSetProbeEntryPointer cached pointer queryHash) after events := by
  obtain ⟨tests, gate⟩ := nativeSetProbeEntryGateRun_exists allocations heap table slots index queryHash cached pointer fields.hashRead fields.keyRead
  by_cases empty : cached = 0 ∧ pointer = 0
  · have unused : NativeSetProbeEntryGateRun allocations heap table slots index queryHash .unused none tests := by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, empty] using gate
    exact ⟨heap, tests, by simpa [nativeSetProbeEntryPrefixOutcome, nativeSetProbeEntryPointer, empty] using NativeSetProbeEntryPrefixRun.unused (object := object) (identity := identity) (dummy := dummy) (unicodeType := unicodeType) (count := count) unused⟩
  · by_cases matching : cached = queryHash
    · have queryNonempty : ¬ (queryHash = 0 ∧ pointer = 0) := by rw [← matching]; exact empty
      have inspect : NativeSetProbeEntryGateRun allocations heap table slots index queryHash .inspect (some pointer) tests := by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, empty, matching, queryNonempty] using gate
      have active := fields.active matching empty
      by_cases same : pointer = identity
      · subst pointer
        exact ⟨heap, tests, by simpa [nativeSetProbeEntryPrefixOutcome, nativeSetProbeEntryPointer, empty, matching, queryNonempty] using NativeSetProbeEntryPrefixRun.identity (object := object) (unicodeType := unicodeType) (count := count) active inspect⟩
      · have needs : nativeSetProbeEntryNeedsTypes cached pointer queryHash identity := ⟨matching, empty, same⟩
        have typeRead := fields.typeRead needs
        by_cases unicode : keyType = unicodeType
        · have queryRead := fields.queryTypeRead needs unicode
          rw [unicode] at typeRead
          by_cases queryUnicode : queryType = unicodeType
          · rw [queryUnicode] at queryRead
            exact ⟨heap, _, by simpa [nativeSetProbeEntryPrefixOutcome, nativeSetProbeEntryPointer, empty, matching, queryNonempty, same, unicode, queryUnicode] using NativeSetProbeEntryPrefixRun.unicodeBoth (object := object) (count := count) same active inspect typeRead queryRead⟩
          · have ready := fields.countWord needs (Or.inr queryUnicode)
            have referenceSubview : NativeWordSubview (nativeReferenceCountBuffer pointer) (nativeObjectHeaderBuffer pointer) := ⟨0, rfl, by change 0 + 1 ≤ 2; decide⟩
            obtain ⟨after, acquireEvents, acquire⟩ := nativeSetCompareAcquireRun_exists allocations heap object pointer table count (fields.tableRead needs (Or.inr queryUnicode))
              (nativeWordOwns_subview allocations _ _ typeRead.owned referenceSubview) ready.1 ready.2.1 ready.2.2
            exact ⟨after, _, by simpa [nativeSetProbeEntryPrefixOutcome, nativeSetProbeEntryPointer, empty, matching, queryNonempty, same, unicode, queryUnicode] using NativeSetProbeEntryPrefixRun.queryOther same active queryUnicode inspect typeRead queryRead acquire⟩
        · have ready := fields.countWord needs (Or.inl unicode)
          have referenceSubview : NativeWordSubview (nativeReferenceCountBuffer pointer) (nativeObjectHeaderBuffer pointer) := ⟨0, rfl, by change 0 + 1 ≤ 2; decide⟩
          obtain ⟨after, acquireEvents, acquire⟩ := nativeSetCompareAcquireRun_exists allocations heap object pointer table count (fields.tableRead needs (Or.inl unicode))
            (nativeWordOwns_subview allocations _ _ typeRead.owned referenceSubview) ready.1 ready.2.1 ready.2.2
          exact ⟨after, _, by simpa [nativeSetProbeEntryPrefixOutcome, nativeSetProbeEntryPointer, empty, matching, queryNonempty, same, unicode] using NativeSetProbeEntryPrefixRun.nonUnicode same active unicode inspect typeRead acquire⟩
    · have skip : NativeSetProbeEntryGateRun allocations heap table slots index queryHash .next none tests := by simpa [nativeSetProbeEntryGate, nativeSetProbeEntryPointer, empty, matching] using gate
      exact ⟨heap, tests, by simpa [nativeSetProbeEntryPrefixOutcome, nativeSetProbeEntryPointer, empty, matching] using NativeSetProbeEntryPrefixRun.next (object := object) (identity := identity) (dummy := dummy) (unicodeType := unicodeType) (count := count) skip⟩

theorem nativeSetProbeEntryPrefixRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (object table slots index queryHash identity dummy unicodeType count : Nat)
    {outcome : NativeSetProbeEntryPrefixOutcome} {pointer : Option Nat} {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count outcome pointer after events) :
    NativeOwnedMemoryRun allocations events heap after ∧ events.length ≤ 9 := by
  cases run with
  | unused gate | next gate | identity active gate =>
    have memory := nativeSetProbeEntryGateRun_memory allocations heap table slots index queryHash gate
    exact ⟨memory.1, by omega⟩
  | nonUnicode different active other gate typeRead acquire =>
    have first := nativeSetProbeEntryGateRun_memory allocations heap table slots index queryHash gate
    have last := nativeSetCompareAcquireRun_memory allocations heap object _ table count acquire
    exact ⟨nativeOwnedMemoryRun_append allocations first.1 (.next (.read typeRead) last.1), by simp only [List.length_append, List.length_cons]; omega⟩
  | queryOther different active other gate typeRead queryRead acquire =>
    have first := nativeSetProbeEntryGateRun_memory allocations heap table slots index queryHash gate
    have last := nativeSetCompareAcquireRun_memory allocations heap object _ table count acquire
    exact ⟨nativeOwnedMemoryRun_append allocations (nativeOwnedMemoryRun_append allocations first.1 (.next (.read typeRead) (.next (.read queryRead) (.done heap)))) last.1,
      by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩
  | unicodeBoth different active gate typeRead queryRead =>
    have first := nativeSetProbeEntryGateRun_memory allocations heap table slots index queryHash gate
    exact ⟨nativeOwnedMemoryRun_append allocations first.1 (.next (.read typeRead) (.next (.read queryRead) (.done heap))), by simp only [List.length_append, List.length_cons, List.length_nil]; omega⟩

theorem nativeSetProbeEntryPrefixRun_comparison_pointer (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (object table slots index queryHash identity dummy unicodeType count pointer : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .comparePending (some pointer) after events) :
    NativeOwnedWordRead allocations heap (nativeSetTableBuffer table slots) (2 * index) pointer ∧ pointer ≠ identity ∧ pointer ≠ dummy ∧
      after pointer = some (count + 1) := by
  cases run with
  | nonUnicode different active other gate typeRead acquire | queryOther different active other gate typeRead queryRead acquire =>
    exact ⟨(nativeSetProbeEntryGateRun_inspect_reads allocations heap table slots index queryHash pointer gate).2, different, active,
      (nativeSetCompareAcquireRun_memory allocations heap object pointer table count acquire).2.1⟩

theorem nativeSetProbeEntryPrefixRun_byte_lifetime (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (wordHeap : NativeWordHeap) (object table slots index queryHash identity dummy unicodeType count : Nat)
    {outcome : NativeSetProbeEntryPrefixOutcome} {pointer : Option Nat} {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryPrefixRun allocations wordHeap object table slots index queryHash identity dummy unicodeType count outcome pointer after events)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap :=
  nativeOwnedMemoryRun_library_lifetime allocations valid (nativeSetProbeEntryPrefixRun_memory allocations wordHeap object table slots index queryHash identity dummy unicodeType count run).1 heap matching

theorem nativeSetProbeEntryPrefix_byte_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (wordHeap : NativeWordHeap) (object table slots index queryHash cached pointer identity dummy unicodeType keyType queryType count : Nat)
    (fields : NativeSetProbeEntryPrefixFields allocations wordHeap object table slots index queryHash cached pointer identity dummy unicodeType keyType queryType count)
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ after events afterHeap,
      NativeSetProbeEntryPrefixRun allocations wordHeap object table slots index queryHash identity dummy unicodeType count
        (nativeSetProbeEntryPrefixOutcome cached pointer queryHash identity unicodeType keyType queryType) (nativeSetProbeEntryPointer cached pointer queryHash) after events ∧
      events.length ≤ 9 ∧ nativeAlignedByteWordHeap afterHeap = after ∧ NativeByteHeapValid afterHeap ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap := by
  obtain ⟨after, events, actual⟩ := nativeSetProbeEntryPrefixRun_exists allocations wordHeap object table slots index queryHash cached pointer identity dummy unicodeType keyType queryType count fields
  obtain ⟨afterHeap, finalMatching, memory⟩ := nativeSetProbeEntryPrefixRun_byte_lifetime allocations valid wordHeap object table slots index queryHash identity dummy unicodeType count actual heap matching
  exact ⟨after, events, afterHeap, actual, (nativeSetProbeEntryPrefixRun_memory allocations wordHeap object table slots index queryHash identity dummy unicodeType count actual).2,
    finalMatching, (nativeByteLibraryLifetimeRun_valid memory valid heapValid).2, memory⟩


theorem nativeSetProbeEntryPrefixRun_compare_header (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (object table slots index queryHash identity dummy unicodeType count pointer : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .comparePending (some pointer) after events) :
    ∃ keyType, NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer pointer) 1 keyType ∧ after (pointer + 8) = some keyType := by
  cases run with
  | nonUnicode different active other gate typeRead acquire =>
    refine ⟨_, typeRead, ?_⟩
    cases acquire with
    | acquire tableRead reference =>
      exact (nativeReferenceCountRun_outside allocations heap pointer reference (pointer + 8) (by omega)).trans typeRead.observed
  | queryOther different active other gate typeRead queryRead acquire =>
    refine ⟨unicodeType, typeRead, ?_⟩
    cases acquire with
    | acquire tableRead reference =>
      exact (nativeReferenceCountRun_outside allocations heap pointer reference (pointer + 8) (by omega)).trans typeRead.observed

theorem nativeSetProbeEntryPrefixRun_unicode_headers (allocations : List NativeWordBuffer) (heap : NativeWordHeap)
    (object table slots index queryHash identity dummy unicodeType count pointer : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetProbeEntryPrefixRun allocations heap object table slots index queryHash identity dummy unicodeType count .unicodePending (some pointer) after events) :
    NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer pointer) 1 unicodeType ∧
    NativeOwnedWordRead allocations heap (nativeObjectHeaderBuffer identity) 1 unicodeType ∧ after = heap := by
  cases run with | unicodeBoth different active gate typeRead queryRead => exact ⟨typeRead, queryRead, rfl⟩

end LNF.Reducible
