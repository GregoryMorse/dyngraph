module

public import LNF.Reducible.SourceNativeRegistryPopulationRetarget

public section

/-! Live C iterator-result references are semantic owners, not invented heap
pointer words. Their actual finite identity list supplements persistent table
and root owners. Source add preserves that live list; signed room is derived
from the persistent address population and the CURRENT transient inventory. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerReferenceCounterCounts (counts : Nat → Nat) (pointer : Nat) (adding : Bool) : Nat → Nat :=
  fun other => if other = pointer then nativeByteCountResult adding (counts pointer) else counts other

@[expose] def NativeIntegerTransientReferenceMatches (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat) : Prop :=
  ∀ pointer, pool pointer → counts pointer =
    ((roots ++ nativeIntegerRegistryReferenceSlots records objects).map Prod.snd).count pointer + temporary.count pointer

theorem nativeIntegerTransientReferenceMatches_empty (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) :
    NativeIntegerTransientReferenceMatches pool counts records objects roots [] ↔ NativeIntegerRegistryReferenceMatches pool counts records objects roots := by
  simp only [NativeIntegerTransientReferenceMatches, NativeIntegerRegistryReferenceMatches, List.count_nil, Nat.add_zero]

theorem nativeIntegerTransientReferenceMatches_acquire (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat)
    (before : NativeIntegerTransientReferenceMatches pool counts records objects roots temporary) (held : Nat) :
    NativeIntegerTransientReferenceMatches pool (nativeIntegerReferenceCounterCounts counts held true) records objects roots (held :: temporary) := by
  intro pointer present
  have initial := before pointer present
  by_cases same : pointer = held
  · subst pointer
    simp only [nativeIntegerReferenceCounterCounts, ↓reduceIte, nativeByteCountResult, List.count_cons_self]
    omega
  · simp only [nativeIntegerReferenceCounterCounts, ite_eq_right same, List.count_cons_of_ne (Ne.symm same)]
    exact initial

theorem nativeIntegerTransientReferenceMatches_release (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat) (held : Nat)
    (before : NativeIntegerTransientReferenceMatches pool counts records objects roots (held :: temporary)) :
    NativeIntegerTransientReferenceMatches pool (nativeIntegerReferenceCounterCounts counts held false) records objects roots temporary := by
  intro pointer present
  have initial := before pointer present
  by_cases same : pointer = held
  · subst pointer
    simp only [List.count_cons_self] at initial
    simp only [nativeIntegerReferenceCounterCounts, ↓reduceIte, nativeByteCountResult, Bool.false_eq_true]
    omega
  · simp only [List.count_cons_of_ne (Ne.symm same)] at initial
    simp only [nativeIntegerReferenceCounterCounts, ite_eq_right same]
    exact initial

theorem nativeIntegerTransientReferenceMatches_room (allocations : List NativeWordBuffer) (valid : NativeWordAllocationsValid allocations)
    (heap : NativeByteHeap) (pool : Nat → Prop) (counts : Nat → Nat) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat)
    (fields : NativeReferenceSlots allocations heap (roots ++ nativeIntegerRegistryReferenceSlots records objects))
    (matching : NativeIntegerTransientReferenceMatches pool counts records objects roots temporary) (live : temporary.length ≤ 2) :
    ∀ pointer, pool pointer → counts pointer + 2 < 2 ^ 63 := by
  have population := nativeReferenceSlots_length_bound allocations valid heap _ fields
  intro pointer present
  have stored := List.count_le_length (a := pointer) (l := (roots ++ nativeIntegerRegistryReferenceSlots records objects).map Prod.snd)
  rw [List.length_map] at stored
  have transient := List.count_le_length (a := pointer) (l := temporary)
  have exactCount := matching pointer present
  have arithmetic : 2 ^ 61 + 4 < 2 ^ 63 := by decide
  omega

theorem nativeIntegerTransientReferenceMatches_release_positive (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat) (held : Nat)
    (before : NativeIntegerTransientReferenceMatches pool counts records objects roots (held :: temporary)) (registered : pool held)
    (persistent : 0 < ((roots ++ nativeIntegerRegistryReferenceSlots records objects).map Prod.snd).count held) :
    1 < counts held ∧ 0 < nativeIntegerReferenceCounterCounts counts held false held := by
  have initial := before held registered
  simp only [List.count_cons_self] at initial
  simp only [nativeIntegerReferenceCounterCounts, ↓reduceIte, nativeByteCountResult, Bool.false_eq_true]
  omega

theorem nativeIntegerRegistryPopulation_source_add_counts (p : NativeIntegerProbeParameters)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat))
    (unique : objects.Nodup) (member : p.object ∈ objects) (state : SourceSetStoredState Int) (present : records p.object = some (p.table, state))
    (query : Int) (malloc : Nat → Option Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (cost : SourceSetCallCost)
    (run : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc query p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) (pointer : Nat) :
    ((roots ++ nativeIntegerRegistryReferenceSlots (nativeIntegerReceiverRecordsWrite records p.object result) objects).map Prod.snd).count pointer =
      ((roots ++ nativeIntegerRegistryReferenceSlots records objects).map Prod.snd).count pointer +
        (if pointer = p.queryPointer then nativeIntegerAddReferenceSpent outcome else 0) := by
  have before := nativeIntegerRegistryReferenceSlots_count_split records objects p.object p.table state member present pointer
  have current := nativeIntegerRegistryReferenceSlots_count_split (nativeIntegerReceiverRecordsWrite records p.object result) objects p.object result.destination result.state member
    (by simp only [nativeIntegerReceiverRecordsWrite, ↓reduceIte]) pointer
  have peers := congrArg (fun slots : List (Nat × Nat) => (slots.map Prod.snd).count pointer)
    (nativeIntegerRegistryExternalSlots_write records objects unique roots p.object result)
  have actual := sourceSetStoredAdd_owned_counts pythonLongHash nativeSetHashWord64 malloc query p.queryPointer run allocation pointer
  simp only [nativeIntegerRegistryExternalSlots, List.map_append, List.count_append] at peers
  simp only [List.map_append, List.count_append]
  omega

theorem nativeIntegerTransientReferenceMatches_source_add (p : NativeIntegerProbeParameters) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) (temporary : List Nat)
    (unique : objects.Nodup) (member : p.object ∈ objects) (state : SourceSetStoredState Int) (present : records p.object = some (p.table, state))
    (matching : NativeIntegerTransientReferenceMatches pool p.counts records objects roots temporary)
    (query : Int) (malloc : Nat → Option Nat) (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (cost : SourceSetCallCost)
    (run : SourceSetStoredCallRun 16 pythonLongHash nativeSetHashWord64 malloc query p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerTransientReferenceMatches pool (nativeIntegerAddCurrentCounts p (p.counts p.queryPointer) outcome)
      (nativeIntegerReceiverRecordsWrite records p.object result) objects roots temporary := by
  intro pointer registered
  have initial := matching pointer registered
  have population := nativeIntegerRegistryPopulation_source_add_counts p records objects roots unique member state present query malloc outcome result cost run allocation pointer
  have current := nativeIntegerAddCurrentCounts_step p (p.counts p.queryPointer) outcome pointer
  have original : nativeIntegerBeforeCounts p (p.counts p.queryPointer) pointer = p.counts pointer := by
    by_cases same : pointer = p.queryPointer <;> simp [nativeIntegerBeforeCounts, same]
  rw [original] at current
  omega

end LNF.Reducible
