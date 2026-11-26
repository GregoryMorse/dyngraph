module

public import LNF.Reducible.SourceNativeSetAddReference

public section

/-! Selected save-table/temporary-INCREF body and literal post-comparison
DECREF/control. Callback execution is an unresolved boundary: return-state
fields are ordinary CURRENT physical inputs, not an initial-to-callback
existence proof. Zero DECREF stops at deallocator handoff. Lookup checks
restart before positive return; add checks positive return before restart. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

inductive NativeSetCompareAcquireRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object key table count : Nat) :
    NativeWordHeap → List NativeOwnedMemoryEvent → Prop where
  | acquire {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} :
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 table →
      NativeReferenceCountRun allocations heap key true count after false events →
      NativeSetCompareAcquireRun allocations heap object key table count after (.read (nativeSetHeaderBuffer object) 5 table :: events)

theorem nativeSetCompareAcquireRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object key table count : Nat)
    (tableRead : NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 table)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer key)) (observed : heap key = some count)
    (positive : 0 < count) (bounded : count + 1 < 2 ^ 63) :
    ∃ after events, NativeSetCompareAcquireRun allocations heap object key table count after events := by
  have reference := nativeReferenceCountRun_exists allocations heap key count owned observed positive (by omega) true (by intro same; exact bounded)
  exact ⟨_, _, .acquire tableRead reference⟩

theorem nativeSetCompareAcquireRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object key table count : Nat)
    {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareAcquireRun allocations heap object key table count after events) :
    NativeOwnedMemoryRun allocations events heap after ∧ after key = some (count + 1) ∧ events.length = 3 := by
  cases run with
  | acquire tableRead reference =>
    have facts := nativeReferenceCountRun_result allocations heap key reference
    exact ⟨.next (.read tableRead) (nativeReferenceCountRun_memory allocations heap key reference), by simpa [nativeReferenceCountResult] using facts.1,
      by simp only [List.length_cons]; omega⟩

inductive NativeSetCompareContinuation where
  | found
  | error
  | restart
  | next
  | deallocatorPending

@[expose] def nativeSetCompareContinuation (adding : Bool) (comparison : Int) (savedTable currentTable startKey currentKey : Nat) : NativeSetCompareContinuation :=
  if adding = true ∧ 0 < comparison then .found
  else if comparison < 0 then .error
  else if currentTable ≠ savedTable then .restart
  else if currentKey ≠ startKey then .restart
  else if 0 < comparison then .found else .next

inductive NativeSetCompareControlRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey : Nat) (comparison : Int) :
    Bool → NativeSetCompareContinuation → List NativeOwnedMemoryEvent → Prop where
  | addFound : 0 < comparison → NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison true .found []
  | error (adding : Bool) : comparison < 0 → NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison adding .error []
  | tableChanged (adding : Bool) (current : Nat) :
      (adding = false ∨ comparison = 0) → 0 ≤ comparison → current ≠ savedTable →
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 current →
      NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison adding .restart [.read (nativeSetHeaderBuffer object) 5 current]
  | keyChanged (adding : Bool) (current : Nat) :
      (adding = false ∨ comparison = 0) → 0 ≤ comparison → current ≠ startKey →
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 savedTable →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer savedTable slots) (2 * index) current →
      NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison adding .restart
        [.read (nativeSetHeaderBuffer object) 5 savedTable, .read (nativeSetTableBuffer savedTable slots) (2 * index) current]
  | lookupFound : 0 < comparison →
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 savedTable →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer savedTable slots) (2 * index) startKey →
      NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison false .found
        [.read (nativeSetHeaderBuffer object) 5 savedTable, .read (nativeSetTableBuffer savedTable slots) (2 * index) startKey]
  | next (adding : Bool) (mask : Nat) : comparison = 0 →
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 savedTable →
      NativeOwnedWordRead allocations heap (nativeSetTableBuffer savedTable slots) (2 * index) startKey →
      NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 4 mask →
      NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison adding .next
        [.read (nativeSetHeaderBuffer object) 5 savedTable, .read (nativeSetTableBuffer savedTable slots) (2 * index) startKey, .read (nativeSetHeaderBuffer object) 4 mask]

structure NativeSetCompareControlFields (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey currentTable currentKey mask : Nat) : Prop where
  tableRead : NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 currentTable
  keyRead : currentTable = savedTable → NativeOwnedWordRead allocations heap (nativeSetTableBuffer savedTable slots) (2 * index) currentKey
  maskRead : currentTable = savedTable → currentKey = startKey → NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 4 mask

theorem nativeSetCompareControlRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey currentTable currentKey mask : Nat)
    (fields : NativeSetCompareControlFields allocations heap object savedTable slots index startKey currentTable currentKey mask)
    (adding : Bool) (comparison : Int) :
    ∃ events, NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison adding
      (nativeSetCompareContinuation adding comparison savedTable currentTable startKey currentKey) events := by
  by_cases positive : 0 < comparison
  · cases adding with
    | true => exact ⟨[], by simpa [nativeSetCompareContinuation, positive] using (NativeSetCompareControlRun.addFound (allocations := allocations) (heap := heap) (object := object) (savedTable := savedTable) (slots := slots) (index := index) (startKey := startKey) positive)⟩
    | false =>
      by_cases tableSame : currentTable = savedTable
      · by_cases keySame : currentKey = startKey
        · have tableRead := fields.tableRead; have keyRead := fields.keyRead tableSame
          rw [tableSame] at tableRead; rw [keySame] at keyRead
          exact ⟨_, by simpa [nativeSetCompareContinuation, positive, tableSame, keySame, show ¬ comparison < 0 by omega] using NativeSetCompareControlRun.lookupFound positive tableRead keyRead⟩
        · have tableRead := fields.tableRead; rw [tableSame] at tableRead
          exact ⟨_, by simpa [nativeSetCompareContinuation, positive, tableSame, keySame, show ¬ comparison < 0 by omega] using NativeSetCompareControlRun.keyChanged false currentKey (Or.inl rfl) (by omega) keySame tableRead (fields.keyRead tableSame)⟩
      · exact ⟨_, by simpa [nativeSetCompareContinuation, tableSame, show ¬ comparison < 0 by omega] using NativeSetCompareControlRun.tableChanged false currentTable (Or.inl rfl) (by omega) tableSame fields.tableRead⟩
  · by_cases negative : comparison < 0
    · exact ⟨[], by simpa [nativeSetCompareContinuation, positive, negative] using NativeSetCompareControlRun.error (allocations := allocations) (heap := heap) (object := object) (savedTable := savedTable) (slots := slots) (index := index) (startKey := startKey) adding negative⟩
    · have zero : comparison = 0 := by omega
      by_cases tableSame : currentTable = savedTable
      · have tableRead := fields.tableRead; rw [tableSame] at tableRead
        by_cases keySame : currentKey = startKey
        · have keyRead := fields.keyRead tableSame; rw [keySame] at keyRead
          exact ⟨_, by simpa [nativeSetCompareContinuation, positive, negative, tableSame, keySame] using NativeSetCompareControlRun.next adding mask zero tableRead keyRead (fields.maskRead tableSame keySame)⟩
        · exact ⟨_, by simpa [nativeSetCompareContinuation, positive, negative, tableSame, keySame] using NativeSetCompareControlRun.keyChanged adding currentKey (Or.inr zero) (by omega) keySame tableRead (fields.keyRead tableSame)⟩
      · exact ⟨_, by simpa [nativeSetCompareContinuation, positive, negative, tableSame] using NativeSetCompareControlRun.tableChanged adding currentTable (Or.inr zero) (by omega) tableSame fields.tableRead⟩

theorem nativeSetCompareControlRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey : Nat) (comparison : Int)
    {adding : Bool} {decision : NativeSetCompareContinuation} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison adding decision events) :
    NativeOwnedMemoryRun allocations events heap heap ∧ events.length ≤ 3 ∧ decision ≠ .deallocatorPending := by
  cases run with
  | addFound | error => exact ⟨.done heap, by simp, by simp⟩
  | tableChanged adding current allowed nonnegative different tableRead => exact ⟨.next (.read tableRead) (.done heap), by simp, by simp⟩
  | keyChanged adding current allowed nonnegative different tableRead keyRead | lookupFound positive tableRead keyRead =>
    exact ⟨.next (.read tableRead) (.next (.read keyRead) (.done heap)), by simp, by simp⟩
  | next adding mask zero tableRead keyRead maskRead => exact ⟨.next (.read tableRead) (.next (.read keyRead) (.next (.read maskRead) (.done heap))), by simp, by simp⟩

theorem nativeOwnedWordRead_frame (allocations : List NativeWordBuffer) (heap after : NativeWordHeap) (buffer : NativeWordBuffer) (index value : Nat)
    (read : NativeOwnedWordRead allocations heap buffer index value)
    (frame : ∀ address, NativeWordMember buffer address → after address = heap address) : NativeOwnedWordRead allocations after buffer index value :=
  ⟨read.owned, read.inside, (frame _ (nativeWordAddress_member buffer index read.inside)).trans read.observed⟩

theorem nativeSetCompareControlFields_frame (allocations : List NativeWordBuffer) (heap after : NativeWordHeap) (object savedTable slots index startKey currentTable currentKey mask : Nat)
    (fields : NativeSetCompareControlFields allocations heap object savedTable slots index startKey currentTable currentKey mask)
    (headerFrame : ∀ address, NativeWordMember (nativeSetHeaderBuffer object) address → after address = heap address)
    (entryFrame : ∀ address, NativeWordMember (nativeSetTableBuffer savedTable slots) address → after address = heap address) :
    NativeSetCompareControlFields allocations after object savedTable slots index startKey currentTable currentKey mask :=
  ⟨nativeOwnedWordRead_frame allocations heap after _ _ _ fields.tableRead headerFrame,
    (fun same => nativeOwnedWordRead_frame allocations heap after _ _ _ (fields.keyRead same) entryFrame),
    (fun tableSame keySame => nativeOwnedWordRead_frame allocations heap after _ _ _ (fields.maskRead tableSame keySame) headerFrame)⟩

inductive NativeSetCompareReturnRun (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey count : Nat)
    (adding : Bool) (comparison : Int) : NativeWordHeap → NativeSetCompareContinuation → List NativeOwnedMemoryEvent → Prop where
  | pending {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent} : count = 1 →
      NativeReferenceCountRun allocations heap startKey false count after true events →
      NativeSetCompareReturnRun allocations heap object savedTable slots index startKey count adding comparison after .deallocatorPending events
  | resume {after : NativeWordHeap} {referenceEvents controlEvents : List NativeOwnedMemoryEvent} {decision : NativeSetCompareContinuation} :
      NativeReferenceCountRun allocations heap startKey false count after false referenceEvents →
      NativeSetCompareControlRun allocations after object savedTable slots index startKey comparison adding decision controlEvents →
      NativeSetCompareReturnRun allocations heap object savedTable slots index startKey count adding comparison after decision (referenceEvents ++ controlEvents)

theorem nativeSetCompareReturnRun_exists (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey count currentTable currentKey mask : Nat)
    (adding : Bool) (comparison : Int)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer startKey)) (observed : heap startKey = some count) (positive : 0 < count) (bounded : count < 2 ^ 63)
    (fields : NativeSetCompareControlFields allocations heap object savedTable slots index startKey currentTable currentKey mask)
    (headerSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer startKey) (nativeSetHeaderBuffer object))
    (entrySeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer startKey) (nativeSetTableBuffer savedTable slots)) :
    ∃ after events, NativeSetCompareReturnRun allocations heap object savedTable slots index startKey count adding comparison after
      (if count = 1 then .deallocatorPending else nativeSetCompareContinuation adding comparison savedTable currentTable startKey currentKey) events := by
  have reference := nativeReferenceCountRun_exists allocations heap startKey count owned observed positive bounded false (by intro impossible; cases impossible)
  by_cases last : count = 1
  · exact ⟨_, _, by simpa [last] using NativeSetCompareReturnRun.pending last (by simpa [last] using reference)⟩
  · have reference : NativeReferenceCountRun allocations heap startKey false count (nativeWordStore heap startKey (count - 1)) false
        [.read (nativeReferenceCountBuffer startKey) 0 count, .write (.store (nativeReferenceCountBuffer startKey) 0 (count - 1))] := by simpa [nativeReferenceCountResult, last] using reference
    have currentFields := nativeSetCompareControlFields_frame allocations heap _ object savedTable slots index startKey currentTable currentKey mask fields
      (nativeReferenceCountRun_frame allocations heap startKey reference _ headerSeparate) (nativeReferenceCountRun_frame allocations heap startKey reference _ entrySeparate)
    obtain ⟨controlEvents, controls⟩ := nativeSetCompareControlRun_exists allocations _ object savedTable slots index startKey currentTable currentKey mask currentFields adding comparison
    exact ⟨_, _, by simpa [last] using NativeSetCompareReturnRun.resume reference controls⟩

theorem nativeSetCompareReturnRun_memory (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey count : Nat) (adding : Bool) (comparison : Int)
    {after : NativeWordHeap} {decision : NativeSetCompareContinuation} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareReturnRun allocations heap object savedTable slots index startKey count adding comparison after decision events) :
    NativeOwnedMemoryRun allocations events heap after ∧ after startKey = some (count - 1) ∧ events.length ≤ 5 ∧ (decision = .deallocatorPending ↔ count = 1) := by
  cases run with
  | pending last reference =>
    have facts := nativeReferenceCountRun_result allocations heap startKey reference
    exact ⟨nativeReferenceCountRun_memory allocations heap startKey reference, by simpa [nativeReferenceCountResult] using facts.1, by omega, by simp [last]⟩
  | resume reference controls =>
    have facts := nativeReferenceCountRun_result allocations heap startKey reference
    have control := nativeSetCompareControlRun_memory allocations _ object savedTable slots index startKey comparison controls
    have notLast : count ≠ 1 := by have handoff := facts.2.2.1; simp at handoff; exact handoff
    exact ⟨nativeOwnedMemoryRun_append allocations (nativeReferenceCountRun_memory allocations heap startKey reference) control.1,
      by simpa [nativeReferenceCountResult] using facts.1, by simp only [List.length_append]; omega, by simp [control.2.2, notLast]⟩

theorem nativeSetCompareReturnRun_byte_lifetime (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (wordHeap : NativeWordHeap) (object savedTable slots index startKey count : Nat) (adding : Bool) (comparison : Int)
    {after : NativeWordHeap} {decision : NativeSetCompareContinuation} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareReturnRun allocations wordHeap object savedTable slots index startKey count adding comparison after decision events)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap :=
  nativeOwnedMemoryRun_library_lifetime allocations valid (nativeSetCompareReturnRun_memory allocations wordHeap object savedTable slots index startKey count adding comparison run).1 heap matching


theorem nativeSetCompareControlRun_positive_add (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey : Nat) (comparison : Int)
    {decision : NativeSetCompareContinuation} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison true decision events)
    (positive : 0 < comparison) : decision = .found ∧ events = [] := by
  cases run with
  | addFound => exact ⟨rfl, rfl⟩
  | error adding negative => omega
  | tableChanged adding current allowed nonnegative different read | keyChanged adding current allowed nonnegative different tableRead keyRead =>
    rcases allowed with impossible | zero
    · cases impossible
    · omega
  | next adding mask zero tableRead keyRead maskRead => omega

theorem nativeSetCompareControlRun_lookup_found_reads (allocations : List NativeWordBuffer) (heap : NativeWordHeap) (object savedTable slots index startKey : Nat) (comparison : Int)
    {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareControlRun allocations heap object savedTable slots index startKey comparison false .found events) :
    NativeOwnedWordRead allocations heap (nativeSetHeaderBuffer object) 5 savedTable ∧
    NativeOwnedWordRead allocations heap (nativeSetTableBuffer savedTable slots) (2 * index) startKey ∧
    events = [.read (nativeSetHeaderBuffer object) 5 savedTable, .read (nativeSetTableBuffer savedTable slots) (2 * index) startKey] := by
  cases run with | lookupFound positive tableRead keyRead => exact ⟨tableRead, keyRead, rfl⟩

theorem nativeSetCompareAcquireRun_byte_lifetime (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (wordHeap : NativeWordHeap) (object key table count : Nat) {after : NativeWordHeap} {events : List NativeOwnedMemoryEvent}
    (run : NativeSetCompareAcquireRun allocations wordHeap object key table count after events)
    (heap : NativeByteHeap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ afterHeap, nativeAlignedByteWordHeap afterHeap = after ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap :=
  nativeOwnedMemoryRun_library_lifetime allocations valid (nativeSetCompareAcquireRun_memory allocations wordHeap object key table count run).1 heap matching

theorem nativeSetCompareReturn_byte_exists (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (wordHeap : NativeWordHeap) (object savedTable slots index startKey count currentTable currentKey mask : Nat) (adding : Bool) (comparison : Int)
    (owned : NativeWordOwns allocations (nativeReferenceCountBuffer startKey)) (observed : wordHeap startKey = some count) (positive : 0 < count) (bounded : count < 2 ^ 63)
    (fields : NativeSetCompareControlFields allocations wordHeap object savedTable slots index startKey currentTable currentKey mask)
    (headerSeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer startKey) (nativeSetHeaderBuffer object))
    (entrySeparate : NativeWordBuffersDisjoint (nativeReferenceCountBuffer startKey) (nativeSetTableBuffer savedTable slots))
    (heap : NativeByteHeap) (heapValid : NativeByteHeapValid heap) (matching : wordHeap = nativeAlignedByteWordHeap heap) :
    ∃ after events afterHeap,
      NativeSetCompareReturnRun allocations wordHeap object savedTable slots index startKey count adding comparison after
        (if count = 1 then .deallocatorPending else nativeSetCompareContinuation adding comparison savedTable currentTable startKey currentKey) events ∧
      after startKey = some (count - 1) ∧ events.length ≤ 5 ∧ nativeAlignedByteWordHeap afterHeap = after ∧ NativeByteHeapValid afterHeap ∧
      NativeByteLibraryLifetimeRun allocations heap (events.map (fun event => NativeByteLibraryLifetimeEvent.memory (nativeWordMemoryEventBytes event))) allocations afterHeap := by
  obtain ⟨after, events, actual⟩ := nativeSetCompareReturnRun_exists allocations wordHeap object savedTable slots index startKey count currentTable currentKey mask adding comparison owned observed positive bounded fields headerSeparate entrySeparate
  obtain ⟨afterHeap, finalMatching, memory⟩ := nativeSetCompareReturnRun_byte_lifetime allocations valid wordHeap object savedTable slots index startKey count adding comparison actual heap matching
  have facts := nativeSetCompareReturnRun_memory allocations wordHeap object savedTable slots index startKey count adding comparison actual
  exact ⟨after, events, afterHeap, actual, facts.2.1, facts.2.2.1, finalMatching, (nativeByteLibraryLifetimeRun_valid memory valid heapValid).2, memory⟩

end LNF.Reducible
