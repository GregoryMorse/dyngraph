module

public import LNF.Reducible.SourceNativeIntegerRegistryGeometry
import LNF.Reducible.SourceNativeIntegerReferencePopulation

public section

/-! Owning slots of the current finite receiver registry. Selecting a receiver
derives its external slice from all actual peer tables and stable root words.
The exact count equation retains pointer multiplicity, including failed adds
that have already inserted the query before allocation failure. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF

@[expose] def nativeIntegerReceiverReferenceSlots (records : Nat → Option (Nat × SourceSetStoredState Int)) (object : Nat) : List (Nat × Nat) :=
  match records object with
  | none => []
  | some (table, state) => nativeSetReferenceSlots table state.array.entries

@[expose] def nativeIntegerRegistryReferenceSlots (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) : List (Nat × Nat) :=
  objects.flatMap (nativeIntegerReceiverReferenceSlots records)

@[expose] def nativeIntegerRegistryExternalSlots (records : Nat → Option (Nat × SourceSetStoredState Int))
    (objects : List Nat) (roots : List (Nat × Nat)) (object : Nat) : List (Nat × Nat) :=
  roots ++ nativeIntegerRegistryReferenceSlots records (objects.erase object)

@[expose] def NativeIntegerRegistryReferenceMatches (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat)) : Prop :=
  ∀ pointer, pool pointer → counts pointer = ((roots ++ nativeIntegerRegistryReferenceSlots records objects).map Prod.snd).count pointer

@[expose] def NativeIntegerReceiverEnumeration (objects : List Nat) (records : Nat → Option (Nat × SourceSetStoredState Int)) : Prop :=
  objects.Nodup ∧ ∀ object, object ∈ objects ↔ ∃ table state, records object = some (table, state)

theorem nativeIntegerRegistryReferenceSlots_member (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (slot : Nat × Nat) (member : slot ∈ nativeIntegerRegistryReferenceSlots records objects) :
    ∃ object table state, object ∈ objects ∧ records object = some (table, state) ∧ slot ∈ nativeSetReferenceSlots table state.array.entries := by
  obtain ⟨object, present, inside⟩ := List.mem_flatMap.mp member
  cases record : records object with
  | none => simp only [nativeIntegerReceiverReferenceSlots, record, List.not_mem_nil] at inside
  | some pair =>
    simp only [nativeIntegerReceiverReferenceSlots, record] at inside
    exact ⟨object, pair.1, pair.2, present, record, inside⟩

theorem nativeIntegerRegistryReferenceSlots_count_split (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (object table : Nat) (state : SourceSetStoredState Int) (member : object ∈ objects) (present : records object = some (table, state)) (pointer : Nat) :
    ((nativeIntegerRegistryReferenceSlots records objects).map Prod.snd).count pointer =
      (sourceSetOwnedIdentities state.array.entries).count pointer +
        ((nativeIntegerRegistryReferenceSlots records (objects.erase object)).map Prod.snd).count pointer := by
  have split := ((List.perm_cons_erase member).flatMap_right (nativeIntegerReceiverReferenceSlots records)).map Prod.snd
  have counts := split.count_eq pointer
  simpa only [nativeIntegerRegistryReferenceSlots, List.flatMap_cons, nativeIntegerReceiverReferenceSlots, present,
    List.map_append, List.count_append, nativeSetReferenceSlots_targets] using counts

theorem nativeIntegerRegistryExternalSlots_write (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat)
    (unique : objects.Nodup) (roots : List (Nat × Nat)) (object : Nat) (result : NativeSetResizeDriverResult Int) :
    nativeIntegerRegistryExternalSlots (nativeIntegerReceiverRecordsWrite records object result) objects roots object =
      nativeIntegerRegistryExternalSlots records objects roots object := by
  unfold nativeIntegerRegistryExternalSlots nativeIntegerRegistryReferenceSlots
  congr 1
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro peer member
  have different := (unique.mem_erase_iff.mp member).1
  simp only [nativeIntegerReceiverReferenceSlots, nativeIntegerReceiverRecordsWrite, ite_eq_right different]

theorem nativeIntegerRegistryReferenceMatches_select (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat))
    (matching : NativeIntegerRegistryReferenceMatches pool counts records objects roots)
    (object table : Nat) (state : SourceSetStoredState Int) (member : object ∈ objects) (present : records object = some (table, state)) :
    NativeIntegerReferenceMatches pool counts (nativeIntegerRegistryExternalSlots records objects roots object) state.array.entries := by
  intro pointer registered
  have split := nativeIntegerRegistryReferenceSlots_count_split records objects object table state member present pointer
  have total := matching pointer registered
  simp only [List.map_append, List.count_append] at total
  simp only [nativeIntegerRegistryExternalSlots, List.map_append, List.count_append]
  omega

theorem nativeIntegerRegistryReferenceMatches_reassemble (pool : Nat → Prop) (counts : Nat → Nat)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat))
    (object table : Nat) (state : SourceSetStoredState Int) (member : object ∈ objects) (present : records object = some (table, state))
    (matching : NativeIntegerReferenceMatches pool counts (nativeIntegerRegistryExternalSlots records objects roots object) state.array.entries) :
    NativeIntegerRegistryReferenceMatches pool counts records objects roots := by
  intro pointer registered
  have split := nativeIntegerRegistryReferenceSlots_count_split records objects object table state member present pointer
  have total := matching pointer registered
  simp only [nativeIntegerRegistryExternalSlots, List.map_append, List.count_append] at total
  simp only [List.map_append, List.count_append]
  omega

theorem nativeIntegerRegistryReferenceMatches_source_add (p : NativeIntegerProbeParameters) (pool : Nat → Prop)
    (records : Nat → Option (Nat × SourceSetStoredState Int)) (objects : List Nat) (roots : List (Nat × Nat))
    (unique : objects.Nodup) (member : p.object ∈ objects) (state : SourceSetStoredState Int)
    (present : records p.object = some (p.table, state))
    (matching : NativeIntegerRegistryReferenceMatches pool p.counts records objects roots)
    (query : Int) (hash : Int → Int) (hashWord : Int → Nat) (malloc : Nat → Option Nat)
    (outcome : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult Int) (cost : SourceSetCallCost)
    (run : SourceSetStoredCallRun 16 hash hashWord malloc query p.queryPointer true state outcome result.state cost)
    (allocation : SourceSetArrayAllocationValid 16 state.array) :
    NativeIntegerRegistryReferenceMatches pool (nativeIntegerAddCurrentCounts p (p.counts p.queryPointer) outcome)
      (nativeIntegerReceiverRecordsWrite records p.object result) objects roots := by
  have selected := nativeIntegerRegistryReferenceMatches_select pool p.counts records objects roots matching p.object p.table state member present
  have after := nativeIntegerReferenceMatches_source_add p pool _ query hash hashWord malloc run allocation selected
  rw [← nativeIntegerRegistryExternalSlots_write records objects unique roots p.object result] at after
  exact nativeIntegerRegistryReferenceMatches_reassemble pool _ _ objects roots p.object result.destination result.state member
    (by simp only [nativeIntegerReceiverRecordsWrite, ↓reduceIte]) after

theorem nativeIntegerReceiverEnumeration_write (objects : List Nat) (records : Nat → Option (Nat × SourceSetStoredState Int))
    (enumeration : NativeIntegerReceiverEnumeration objects records) (object : Nat) (member : object ∈ objects) (result : NativeSetResizeDriverResult Int) :
    NativeIntegerReceiverEnumeration objects (nativeIntegerReceiverRecordsWrite records object result) := by
  refine ⟨enumeration.1, ?_⟩
  intro peer
  by_cases same : peer = object
  · subst peer
    simp only [nativeIntegerReceiverRecordsWrite, ↓reduceIte]
    exact ⟨fun _ => ⟨result.destination, result.state, rfl⟩, fun _ => member⟩
  · simp only [nativeIntegerReceiverRecordsWrite, ite_eq_right same]
    exact enumeration.2 peer

end LNF.Reducible
