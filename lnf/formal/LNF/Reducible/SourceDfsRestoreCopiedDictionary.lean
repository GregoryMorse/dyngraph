module

public import LNF.Reducible.SourceDfsRestoreComprehension

public section

/-! Existing target update uses the WHOLE produced temporary dictionary. Its
    copied array registry is a proved output of the preceding comprehension.
    Both child and interval restoration construct the joint registry. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem childRegistry_afterUpdate {before : OwnedHeap} {after : Heap} {target source : Nat}
    (registry : ChildCellRegistry before (.reference target))
    (copies : ArrayCellRegistry before source StorageRole.childList)
    (run : dictionaryUpdate before.heap (.reference target) (.reference source) = some after) :
    ChildCellRegistry ⟨after, before.owners⟩ (.reference target) := by
  obtain ⟨dictionary, old, order, reference, targetRead, owned⟩ := registry.dictionary
  have same : target = dictionary := Value.reference.inj reference
  have typed : before.heap target = some (.dictionary old order) := by simpa [same] using targetRead
  obtain ⟨entries, sourceOrder, sourceRead⟩ := copies.typed
  have result := dictionaryUpdate_result typed sourceRead run
  have targetAfter : after target = some (.dictionary (dictionaryOverlay old entries)
      (order ++ sourceOrder.filter (fun key => decide (old key = none)))) := by
    rw [result]
    exact replaceObject_at _ _ _
  refine ⟨⟨target, _, _, rfl, targetAfter, by simpa [same] using owned⟩, ?_⟩
  intro key value read
  have lookup : dictionaryOverlay old entries key = some value := by simpa only [readSubscript, targetAfter] using read
  cases sourceValue : entries key with
  | none =>
    have beforeRead : readSubscript before.heap (.reference target) (.integer key) = some value := by
      simpa [readSubscript, typed, dictionaryOverlay, sourceValue] using lookup
    obtain ⟨address, values, equal, role, array⟩ := registry.cells key value beforeRead
    exact ⟨address, values, equal, role, (dictionaryUpdate_arrayFrame array run).trans array⟩
  | some copied =>
    have equal : copied = value := by simpa [dictionaryOverlay, sourceValue] using lookup
    have copiedRead : readSubscript before.heap (.reference source) (.integer key) = some value := by
      simp [readSubscript, sourceRead, sourceValue, equal]
    obtain ⟨address, values, reference, role, array⟩ := copies.cells key value copiedRead
    exact ⟨address, values, reference, role, (dictionaryUpdate_arrayFrame array run).trans array⟩

theorem timestampStorage_afterUpdate {owners : StorageOwners} {heap after : Heap} {intervals reverse : Value} {source : Nat}
    (storage : TimestampStorage owners heap intervals reverse)
    (copies : ArrayCellRegistry ⟨heap, owners⟩ source StorageRole.intervalList)
    (run : dictionaryUpdate heap intervals (.reference source) = some after) :
    Nonempty (TimestampStorage owners after intervals reverse) := by
  obtain ⟨entries, order, sourceRead⟩ := copies.typed
  have sourceTyped : heap source = some (.dictionary entries order) := sourceRead
  have actual := run
  rw [storage.intervalReference] at actual
  have result := dictionaryUpdate_result storage.intervalHeap sourceTyped actual
  have targetAfter : after storage.intervalAddress = some (.dictionary (dictionaryOverlay storage.intervalEntries entries)
      (storage.intervalOrder ++ order.filter (fun key => decide (storage.intervalEntries key = none)))) := by
    rw [result]
    exact replaceObject_at _ _ _
  refine ⟨{
    intervalAddress := storage.intervalAddress
    intervalReference := storage.intervalReference
    intervalOwned := storage.intervalOwned
    intervalEntries := dictionaryOverlay storage.intervalEntries entries
    intervalOrder := storage.intervalOrder ++ order.filter (fun key => decide (storage.intervalEntries key = none))
    intervalHeap := targetAfter
    reverseAddress := storage.reverseAddress
    reverseReference := storage.reverseReference
    reverseOwned := storage.reverseOwned
    cellsOwned := ?_ }⟩
  intro key value read
  have lookup : dictionaryOverlay storage.intervalEntries entries key = some value := by
    simpa only [storage.intervalReference, readSubscript, targetAfter] using read
  cases sourceValue : entries key with
  | none =>
    have beforeRead : readSubscript heap intervals (.integer key) = some value := by
      simpa [storage.intervalReference, readSubscript, storage.intervalHeap, dictionaryOverlay, sourceValue] using lookup
    exact storage.cellsOwned key value beforeRead
  | some copied =>
    have equal : copied = value := by simpa [dictionaryOverlay, sourceValue] using lookup
    have copiedRead : readSubscript heap (.reference source) (.integer key) = some value := by
      simp [readSubscript, sourceTyped, sourceValue, equal]
    obtain ⟨address, values, reference, owned, array⟩ := copies.cells key value copiedRead
    exact ⟨address, reference, owned⟩

theorem jointBackendStorage_childUpdate {before : OwnedHeap} {after : Heap} {tree children intervals reverse source : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (copies : ArrayCellRegistry before source StorageRole.childList)
    (run : dictionaryUpdate before.heap (.reference children) (.reference source) = some after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  obtain ⟨dictionary, entries, order, reference, typed, owned⟩ := storage.children.dictionary
  have same : children = dictionary := Value.reference.inj reference
  obtain ⟨sourceEntries, sourceOrder, sourceRead⟩ := copies.typed
  have frame := dictionaryUpdate_roleFrame (by simpa [same] using typed) sourceRead (by simpa [same] using owned) run
  have clockFrame : ClockStorageFrame before.owners before.heap after := by
    intro address role roleOwner clock
    exact frame address role roleOwner (by intro equal; rw [equal] at clock; cases clock)
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.fields (dictionaryUpdate_dictionaryMutation run)
  obtain ⟨clock⟩ := storage.clock
  exact ⟨live storage.live, fields, childRegistry_afterUpdate storage.children copies run,
    ⟨timestampStorage_afterTreeFrame clock clockFrame⟩,
    graphSource_afterRoleFrame storage.graph frame (by decide) (by decide)⟩

theorem jointBackendStorage_intervalUpdate {before : OwnedHeap} {after : Heap} {tree children intervals reverse source : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (copies : ArrayCellRegistry before source StorageRole.intervalList)
    (run : dictionaryUpdate before.heap (.reference intervals) (.reference source) = some after) :
    JointBackendStorage ⟨after, before.owners⟩ tree children intervals reverse graphLayout root successors := by
  obtain ⟨clock⟩ := storage.clock
  have same : intervals = clock.intervalAddress := Value.reference.inj clock.intervalReference
  obtain ⟨entries, order, sourceRead⟩ := copies.typed
  have frame := dictionaryUpdate_roleFrame (by simpa [same] using clock.intervalHeap) sourceRead
    (by simpa [same] using clock.intervalOwned) run
  obtain ⟨fields, live⟩ := treeFieldRegistry_dictionary storage.fields (dictionaryUpdate_dictionaryMutation run)
  exact ⟨live storage.live, fields, childRegistry_afterRole storage.children frame (by decide) (by intro node; simp),
    timestampStorage_afterUpdate clock copies run,
    graphSource_afterRoleFrame storage.graph frame (by decide) (by decide)⟩

inductive SourceCopiedDictionaryRestoreRun (target source temporary : Nat) (family : Int → StorageRole)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {cleared : Heap} {copied : OwnedHeap} {after : Heap}
      (clear : dictionaryClear before.heap (.reference target) = some cleared)
      (copy : SourceListComprehensionRun source temporary family ⟨cleared, before.owners⟩ copied)
      (update : dictionaryUpdate copied.heap (.reference target) (.reference temporary) = some after) :
      SourceCopiedDictionaryRestoreRun target source temporary family before ⟨after, copied.owners⟩

theorem sourceCopiedChildRestore_projection {before after : OwnedHeap} {tree children intervals reverse source temporary : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : SourceCopiedDictionaryRestoreRun children source temporary StorageRole.childList before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | restore clear copy update =>
    obtain ⟨copied, registry, owned⟩ := sourceListComprehension_projection (jointBackendStorage_childClear storage clear) copy
    exact jointBackendStorage_childUpdate copied registry update

theorem sourceCopiedIntervalRestore_projection {before after : OwnedHeap} {tree children intervals reverse source temporary : Nat}
    {graphLayout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (storage : JointBackendStorage before tree children intervals reverse graphLayout root successors)
    (run : SourceCopiedDictionaryRestoreRun intervals source temporary StorageRole.intervalList before after) :
    JointBackendStorage after tree children intervals reverse graphLayout root successors := by
  cases run with
  | restore clear copy update =>
    obtain ⟨copied, registry, owned⟩ := sourceListComprehension_projection (jointBackendStorage_intervalClear storage clear) copy
    exact jointBackendStorage_intervalUpdate copied registry update

theorem sourceCopiedRestore_attributeFrame {before after : OwnedHeap} {tree target source temporary : Nat}
    {entries : String → Option Value} {order : List String} {family : Int → StorageRole}
    (typed : before.heap tree = some (.attributes entries order))
    (run : SourceCopiedDictionaryRestoreRun target source temporary family before after) : after.heap tree = before.heap tree := by
  cases run with
  | restore clear copy update =>
    have first := dictionaryMutation_attributeObjectFrame typed (dictionaryClear_mutation clear)
    have middle := sourceListComprehension_attributeFrame (first.trans typed) copy
    have last := dictionaryMutation_attributeObjectFrame (middle.trans (first.trans typed)) (dictionaryUpdate_dictionaryMutation update)
    exact last.trans (middle.trans first)

theorem sourceCopiedRestore_dictionaryType {before after : OwnedHeap} {dictionary target source temporary : Nat}
    {family : Int → StorageRole} (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : SourceCopiedDictionaryRestoreRun target source temporary family before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | restore clear copy update =>
    exact dictionaryType_dictionaryMutation
      (sourceListComprehension_dictionaryType (dictionaryType_dictionaryMutation typed (dictionaryClear_mutation clear)) copy)
      (dictionaryUpdate_dictionaryMutation update)

end LNF.Reducible.DfsD3
