module

public import LNF.Reducible.SourceLnfDeletionRejectRollback

public section

/-! Finite direct dependency of the enabled rejection crosscheck: the offline
    oracle allocates a private union-find, whose parent writes are not readonly.
    Closure of newly allocated attribute/dictionary references is derived from
    the constructor and preserved by its exact operations. No runtime layer. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def sourceOfflineValueFresh (origin : Heap) : Value → Prop
  | .reference address => origin address = none
  | _ => True

@[expose] def sourceOfflineObjectClosed (origin : Heap) : Object → Prop
  | .attributes entries _ => ∀ name value, entries name = some value → sourceOfflineValueFresh origin value
  | .dictionary entries _ => ∀ key value, entries key = some value → sourceOfflineValueFresh origin value
  | _ => True

structure SourceOfflinePrivateMemory (origin state : OwnedHeap) : Prop where
  live : StorageLive state
  objects : ExistingObjectFrame origin.heap state.heap
  owners : ∀ address role, origin.owners address = some role → state.owners address = some role
  closed : ∀ address object, origin.heap address = none → state.heap address = some object → sourceOfflineObjectClosed origin.heap object

theorem sourceOfflinePrivateMemory_start {state : OwnedHeap} (live : StorageLive state) :
    SourceOfflinePrivateMemory state state := by
  refine ⟨live, fun _ _ _ => rfl, fun _ _ owned => owned, ?_⟩
  intro address object fresh typed
  rw [fresh] at typed
  cases typed

theorem sourceOfflinePrivateMemory_allocate {origin before after : OwnedHeap} {address : Nat}
    {role : StorageRole} {object : Object} (memory : SourceOfflinePrivateMemory origin before)
    (closed : sourceOfflineObjectClosed origin.heap object)
    (run : allocateOwned before address role object = some after) :
    SourceOfflinePrivateMemory origin after ∧ origin.heap address = none := by
  obtain ⟨heap, owners⟩ := allocateOwned_result run
  refine ⟨⟨allocateOwned_live memory.live run,
    existingObjects_trans memory.objects (allocateOwned_existingObjects run), ?_, ?_⟩,
    sourceAllocation_originalFresh memory.objects run⟩
  · intro location oldRole owned
    exact (allocateOwned_old_frame memory.live (memory.owners _ _ owned) run).2.trans (memory.owners _ _ owned)
  · intro location current fresh typed
    by_cases same : location = address
    · subst location
      have equal : object = current := by simpa [heap, replaceObject] using typed
      simpa [← equal] using closed
    · exact memory.closed location current fresh (by simpa [heap, replaceObject, same] using typed)

theorem sourceOfflinePrivateMemory_replace {origin before : OwnedHeap} {address : Nat} {object : Object}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap address = none)
    (closed : sourceOfflineObjectClosed origin.heap object) :
    SourceOfflinePrivateMemory origin ⟨replaceObject before.heap address object, before.owners⟩ := by
  refine ⟨replaceObject_storageLive _ _ memory.live, ?_, memory.owners, ?_⟩
  · intro location oldObject typed
    have different : location ≠ address := by intro same; rw [same, fresh] at typed; cases typed
    exact (replaceObject_other _ _ _ _ different).trans (memory.objects _ _ typed)
  · intro location current originalFresh typed
    by_cases same : location = address
    · subst location
      have equal : object = current := by simpa [replaceObject] using typed
      simpa [← equal] using closed
    · exact memory.closed location current originalFresh (by simpa [replaceObject, same] using typed)

theorem sourceOfflinePrivateMemory_attributeRead {origin state : OwnedHeap} {address : Nat}
    {name : String} {value : Value} (memory : SourceOfflinePrivateMemory origin state)
    (fresh : origin.heap address = none) (read : readAttribute state.heap (.reference address) name = some value) :
    sourceOfflineValueFresh origin.heap value := by
  cases typed : state.heap address <;> simp [readAttribute, typed] at read
  rename_i object
  cases object <;> simp at read
  exact memory.closed _ _ fresh typed name value read

theorem sourceOfflinePrivateMemory_dictionaryRead {origin state : OwnedHeap} {address : Nat}
    {key : Int} {value : Value} (memory : SourceOfflinePrivateMemory origin state)
    (fresh : origin.heap address = none) (typed : ∃ entries order, state.heap address = some (.dictionary entries order))
    (read : readSubscript state.heap (.reference address) (.integer key) = some value) :
    sourceOfflineValueFresh origin.heap value := by
  obtain ⟨entries, order, actual⟩ := typed
  exact memory.closed _ _ fresh actual key value (by simpa [readSubscript, actual] using read)

theorem sourceOfflinePrivateMemory_assign {origin before after : OwnedHeap} {address : Nat}
    {name : String} {value : Value} (memory : SourceOfflinePrivateMemory origin before)
    (fresh : origin.heap address = none)
    (run : ownedTreeAttributeAssign before address name value = some after)
    (valueFresh : sourceOfflineValueFresh origin.heap value) : SourceOfflinePrivateMemory origin after := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases typed : before.heap address with
  | none => simp [treeAttributeAssign, typed] at actual
  | some object =>
    cases object <;> simp [treeAttributeAssign, typed] at actual
    rename_i entries order
    have oldClosed := memory.closed _ _ fresh typed
    have nextClosed : sourceOfflineObjectClosed origin.heap (.attributes
        (fun current => if current = name then some value else entries current)
        (if entries name = none then order ++ [name] else order)) := by
      intro current entry read
      by_cases same : current = name
      · have equal : value = entry := by simpa [same] using read
        simpa [← equal] using valueFresh
      · exact oldClosed current entry (by simpa [same] using read)
    have next := sourceOfflinePrivateMemory_replace memory fresh nextClosed
    have equal : after = ⟨replaceObject before.heap address (.attributes
        (fun current => if current = name then some value else entries current)
        (if entries name = none then order ++ [name] else order)), before.owners⟩ := by
      have owners := ownedTreeAttributeAssign_owners run
      cases after
      simp only [OwnedHeap.mk.injEq]
      exact ⟨actual.symm, owners⟩
    simpa [equal] using next

theorem sourceOfflinePrivateMemory_dictionaryWrite {origin before : OwnedHeap} {after : Heap}
    {address : Nat} {key : Int} {value : Value} (memory : SourceOfflinePrivateMemory origin before)
    (fresh : origin.heap address = none)
    (run : dictionaryWrite before.heap (.reference address) key value = some after)
    (valueFresh : sourceOfflineValueFresh origin.heap value) :
    SourceOfflinePrivateMemory origin ⟨after, before.owners⟩ := by
  cases typed : before.heap address <;> simp [dictionaryWrite, typed] at run
  rename_i object
  cases object <;> simp at run
  rename_i entries order
  have oldClosed := memory.closed _ _ fresh typed
  have nextClosed : sourceOfflineObjectClosed origin.heap (.dictionary
      (fun current => if current = key then some value else entries current)
      (if entries key = none then order ++ [key] else order)) := by
    intro current entry read
    by_cases same : current = key
    · have equal : value = entry := by simpa [same] using read
      simpa [← equal] using valueFresh
    · exact oldClosed current entry (by simpa [same] using read)
  rw [← run]
  exact sourceOfflinePrivateMemory_replace memory fresh nextClosed

theorem sourceOfflinePrivateMemory_set {origin before : OwnedHeap} {after : Heap}
    {address : Nat} {method : NativeGraphSetMethod} {value : Int}
    (memory : SourceOfflinePrivateMemory origin before) (fresh : origin.heap address = none)
    (run : SourceNativeGraphSetRun method before.heap (.reference address) value after) :
    SourceOfflinePrivateMemory origin ⟨after, before.owners⟩ := by
  refine ⟨sourceLnfNativeSet_storageLive memory.live run,
    sourceLnfFreshSet_oldFrame fresh memory.objects run, memory.owners, ?_⟩
  intro location object originalFresh typed
  cases object <;> try trivial
  · rename_i entries order
    have oldTyped : before.heap location = some (.dictionary entries order) := by
      obtain ⟨actualAddress, previous, current, reference, previousTyped, currentTyped, rest⟩ := sourceNativeGraphSetRun_membership run
      have equal : address = actualAddress := Value.reference.inj reference
      subst actualAddress
      change after location = _ at typed
      have different : location ≠ address := by intro same; rw [same, currentTyped] at typed; cases typed
      exact (sourceNativeGraphSetRun_addressFrame different run).symm.trans typed
    exact memory.closed _ _ originalFresh oldTyped
  · rename_i entries order
    have oldTyped : before.heap location = some (.attributes entries order) := by
      obtain ⟨actualAddress, previous, current, reference, previousTyped, currentTyped, rest⟩ := sourceNativeGraphSetRun_membership run
      have equal : address = actualAddress := Value.reference.inj reference
      subst actualAddress
      change after location = _ at typed
      have different : location ≠ address := by intro same; rw [same, currentTyped] at typed; cases typed
      exact (sourceNativeGraphSetRun_addressFrame different run).symm.trans typed
    exact memory.closed _ _ originalFresh oldTyped

end LNF.Reducible.DfsD3
