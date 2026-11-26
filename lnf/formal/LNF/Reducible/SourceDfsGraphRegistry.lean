module

public import LNF.Reducible.SourceDfsBackendCore

public section

/-! Graph registry over ALL actual integer keys, independent of a fixed node
    universe or successor payload. It accepts aliased successor sets. Current
    graph decoding at a backend call uses ordinary current reads, not old data. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure GraphCellRegistry (state : OwnedHeap) (dictionary : Nat) : Prop where
  owned : state.owners dictionary = some graphDictionaryRole
  typed : ∃ entries order, state.heap dictionary = some (.dictionary entries order)
  cells : ∀ key value, readSubscript state.heap (.reference dictionary) (.integer key) = some value →
    ∃ address values, value = .reference address ∧ state.owners address = some graphSuccessorRole ∧
      state.heap address = some (.set values)

theorem graphRegistry_empty {before after : OwnedHeap} {dictionary : Nat}
    (run : allocateOwned before dictionary graphDictionaryRole (.dictionary (fun _ => none) []) = some after) :
    GraphCellRegistry after dictionary := by
  have typed := (allocateOwned_new_role run).2
  refine ⟨(allocateOwned_new_role run).1, ⟨(fun _ => none), [], typed⟩, ?_⟩
  intro key value read
  simp [readSubscript, typed] at read

theorem graphRegistry_allocate {before after : OwnedHeap} {dictionary address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (registry : GraphCellRegistry before dictionary)
    (run : allocateOwned before address role object = some after) : GraphCellRegistry after dictionary := by
  have frame := allocateOwned_old_frame live registry.owned run
  obtain ⟨entries, order, typed⟩ := registry.typed
  refine ⟨frame.2.trans registry.owned, ⟨entries, order, frame.1.trans typed⟩, ?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript, frame.1] using read
  obtain ⟨cell, values, reference, owned, setRead⟩ := registry.cells key value beforeRead
  have keep := allocateOwned_old_frame live owned run
  exact ⟨cell, values, reference, keep.2.trans owned, keep.1.trans setRead⟩

theorem graphRegistry_privateFrame {before after : OwnedHeap} {dictionary : Nat}
    (registry : GraphCellRegistry before dictionary) (frame : PrivateStorageFrame before after) :
    GraphCellRegistry after dictionary := by
  have dictFrame := frame dictionary 5 registry.owned
  obtain ⟨entries, order, typed⟩ := registry.typed
  refine ⟨dictFrame.2.trans registry.owned, ⟨entries, order, dictFrame.1.trans typed⟩, ?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript, dictFrame.1] using read
  obtain ⟨cell, values, reference, owned, setRead⟩ := registry.cells key value beforeRead
  have keep := frame cell 6 owned
  exact ⟨cell, values, reference, keep.2.trans owned, keep.1.trans setRead⟩

theorem graphRegistry_roleFrame {before : OwnedHeap} {after : Heap} {dictionary : Nat} {role : StorageRole}
    (registry : GraphCellRegistry before dictionary) (frame : RoleHeapFrame before.owners before.heap after role)
    (dictDifferent : graphDictionaryRole ≠ role) (setDifferent : graphSuccessorRole ≠ role) :
    GraphCellRegistry ⟨after, before.owners⟩ dictionary := by
  have dictFrame := frame dictionary _ registry.owned dictDifferent
  obtain ⟨entries, order, typed⟩ := registry.typed
  refine ⟨registry.owned, ⟨entries, order, dictFrame.trans typed⟩, ?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript, dictFrame] using read
  obtain ⟨cell, values, reference, owned, setRead⟩ := registry.cells key value beforeRead
  exact ⟨cell, values, reference, owned, (frame cell _ owned setDifferent).trans setRead⟩

theorem graphRegistry_array {before : OwnedHeap} {after : Heap} {dictionary : Nat}
    (registry : GraphCellRegistry before dictionary) (run : ArrayMutation before.heap after) :
    GraphCellRegistry ⟨after, before.owners⟩ dictionary := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have frame := arrayMutation_dictionary _ _ run _ _ _ typed
  refine ⟨registry.owned, ⟨entries, order, frame.trans typed⟩, ?_⟩
  intro key value read
  have beforeRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
    simpa only [readSubscript, frame] using read
  obtain ⟨cell, values, reference, owned, setRead⟩ := registry.cells key value beforeRead
  cases run with
  | @change address old next array =>
    have different : cell ≠ address := by
      intro same
      rw [same, array] at setRead
      cases setRead
    exact ⟨cell, values, reference, owned, (replaceObject_other _ _ _ _ different).trans setRead⟩

theorem graphRegistry_set {before : OwnedHeap} {after : Heap} {dictionary : Nat}
    (registry : GraphCellRegistry before dictionary) (run : SetMutation before.heap after) :
    GraphCellRegistry ⟨after, before.owners⟩ dictionary := by
  cases run with
  | @change address old next actual =>
    obtain ⟨entries, order, typed⟩ := registry.typed
    have different : dictionary ≠ address := by
      intro same
      rw [same, actual] at typed
      cases typed
    have frame := replaceObject_other before.heap address dictionary (.set next) different
    refine ⟨registry.owned, ⟨entries, order, frame.trans typed⟩, ?_⟩
    intro key value read
    have beforeRead : readSubscript before.heap (.reference dictionary) (.integer key) = some value := by
      simpa only [readSubscript, frame] using read
    obtain ⟨cell, values, reference, owned, setRead⟩ := registry.cells key value beforeRead
    by_cases same : cell = address
    · exact ⟨cell, next, reference, owned, by simp [replaceObject, same]⟩
    · exact ⟨cell, values, reference, owned, (replaceObject_other _ _ _ _ same).trans setRead⟩

theorem graphRegistry_store {before : OwnedHeap} {after : Heap} {dictionary cell : Nat} {key : Int} {values : List Value}
    (registry : GraphCellRegistry before dictionary) (owned : before.owners cell = some graphSuccessorRole)
    (setRead : before.heap cell = some (.set values))
    (run : dictionaryWrite before.heap (.reference dictionary) key (.reference cell) = some after) :
    GraphCellRegistry ⟨after, before.owners⟩ dictionary := by
  obtain ⟨entries, order, typed⟩ := registry.typed
  have target := dictionaryWrite_dictionary _ _ _ _ _ _ _ typed run
  have setFrame : ∀ address contents, before.heap address = some (.set contents) → after address = before.heap address := by
    intro address contents actual
    exact dictionaryWrite_addressFrame run (by intro same; rw [same, typed] at actual; cases actual)
  refine ⟨registry.owned, ⟨_, _, target⟩, ?_⟩
  intro current value read
  have lookup : (if current = key then some (.reference cell) else entries current) = some value := by
    simpa only [readSubscript, target] using read
  by_cases same : current = key
  · have reference : .reference cell = value := by simpa [same] using lookup
    exact ⟨cell, values, reference.symm, owned, (setFrame _ _ setRead).trans setRead⟩
  · have beforeRead : readSubscript before.heap (.reference dictionary) (.integer current) = some value := by
      simpa [readSubscript, typed, same] using lookup
    obtain ⟨address, contents, reference, cellOwner, actual⟩ := registry.cells current value beforeRead
    exact ⟨address, contents, reference, cellOwner, (setFrame _ _ actual).trans actual⟩

universe u
variable {N : Type u}

theorem graphRegistry_currentMemory {state : OwnedHeap} {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (registry : GraphCellRegistry state layout.dictionary) (reads : GraphInputReads state.heap layout root successors) :
    GraphSourceMemory state layout root successors := by
  refine ⟨registry.owned, reads.dictionary, reads.cellRead, reads.sets, ?_, reads.realChildren⟩
  intro node nonRoot
  obtain ⟨cell, values, reference, owned, setRead⟩ := registry.cells _ _ (reads.cellRead node nonRoot)
  have same : layout.cell node = cell := Value.reference.inj reference
  simpa [same] using owned

structure NativeGraphInputReads (heap : Heap) (dictionary : Nat) : Prop where
  typed : ∃ entries order, heap dictionary = some (.dictionary entries order)
  cells : ∀ key value, readSubscript heap (.reference dictionary) (.integer key) = some value →
    ∃ address values, value = .reference address ∧ heap address = some (.set values)

@[expose] noncomputable def nativeGraphOwners (heap : Heap) (dictionary : Nat) : StorageOwners := by
  classical
  exact fun address => if address = dictionary then some graphDictionaryRole else
    if ∃ key, readSubscript heap (.reference dictionary) (.integer key) = some (.reference address)
      then some graphSuccessorRole else none

@[expose] noncomputable def taggedNativeGraph (heap : Heap) (dictionary : Nat) : OwnedHeap := ⟨heap, nativeGraphOwners heap dictionary⟩

theorem nativeGraphInput_registry {heap : Heap} {dictionary : Nat} (reads : NativeGraphInputReads heap dictionary) :
    StorageLive (taggedNativeGraph heap dictionary) ∧ GraphCellRegistry (taggedNativeGraph heap dictionary) dictionary := by
  classical
  have separate : ∀ key cell, readSubscript heap (.reference dictionary) (.integer key) = some (.reference cell) → cell ≠ dictionary := by
    intro key cell read same
    obtain ⟨address, values, reference, setRead⟩ := reads.cells key _ read
    have equal : cell = address := Value.reference.inj reference
    obtain ⟨entries, order, typed⟩ := reads.typed
    rw [← equal, same, typed] at setRead
    cases setRead
  have live : StorageLive (taggedNativeGraph heap dictionary) := by
    intro address role owned
    dsimp [taggedNativeGraph, nativeGraphOwners] at owned
    split at owned
    · rename_i same
      subst address
      obtain ⟨entries, order, typed⟩ := reads.typed
      exact ⟨.dictionary entries order, typed⟩
    · split at owned
      · rename_i found
        obtain ⟨key, read⟩ := found
        obtain ⟨cell, values, reference, actual⟩ := reads.cells key _ read
        have same : address = cell := Value.reference.inj reference
        exact ⟨.set values, by simpa [taggedNativeGraph, same] using actual⟩
      · cases owned
  refine ⟨live, ⟨by simp [taggedNativeGraph, nativeGraphOwners], reads.typed, ?_⟩⟩
  intro key value read
  have rawRead : readSubscript heap (.reference dictionary) (.integer key) = some value := read
  obtain ⟨cell, values, reference, typed⟩ := reads.cells key value rawRead
  have lookup : readSubscript heap (.reference dictionary) (.integer key) = some (.reference cell) := by simpa [reference] using rawRead
  exact ⟨cell, values, reference, by simp [taggedNativeGraph, nativeGraphOwners, separate key cell lookup, show ∃ key, readSubscript heap (.reference dictionary) (.integer key) = some (.reference cell) from ⟨key, lookup⟩], typed⟩

end LNF.Reducible.DfsD3
