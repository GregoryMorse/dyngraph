module

public import LNF.Reducible.SourceDfsChildMemory

public section

/-! Constructor provenance for the actual successor dictionary and its lists.
    Tree.__init__ evaluates {root:[]} by making a fresh list, then a fresh
    dictionary holding that reference. Tree.add_node makes another fresh list
    and stores its reference. Roles/types below are outputs of those operations.
    Complete instance attribute initialization and caller history are separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure ChildCellRegistry (state : OwnedHeap) (receiver : Value) : Prop where
  dictionary : ∃ address entries order, receiver = .reference address ∧
    state.heap address = some (.dictionary entries order) ∧ state.owners address = some .childDictionary
  cells : ∀ node value, readSubscript state.heap receiver (.integer node) = some value →
    ∃ address values, value = .reference address ∧ state.owners address = some (.childList node) ∧
      state.heap address = some (.array values)

inductive RootChildDictionaryRun (before : OwnedHeap) (root : Int) (cell dictionary : Nat) : OwnedHeap → Prop where
  | create {middle after : OwnedHeap}
      (list : allocateOwned before cell (.childList root) (.array []) = some middle)
      (dict : allocateOwned middle dictionary .childDictionary
        (.dictionary (fun key => if key = root then some (.reference cell) else none) [root]) = some after) :
      RootChildDictionaryRun before root cell dictionary after

theorem rootChildDictionary_registry {before after : OwnedHeap} {root : Int} {cell dictionary : Nat}
    (live : StorageLive before) (run : RootChildDictionaryRun before root cell dictionary after) :
    ChildCellRegistry after (.reference dictionary) ∧ StorageLive after := by
  cases run with
  | create list dict =>
    have middleLive := allocateOwned_live live list
    have cellRole := (allocateOwned_new_role list).1
    have cellHeap := (allocateOwned_new_role list).2
    have frame := allocateOwned_old_frame middleLive cellRole dict
    have dictionaryHeap := (allocateOwned_new_role dict).2
    refine ⟨⟨⟨dictionary, _, [root], rfl, dictionaryHeap, (allocateOwned_new_role dict).1⟩, ?_⟩,
      allocateOwned_live middleLive dict⟩
    intro node value read
    simp only [readSubscript, dictionaryHeap] at read
    by_cases same : node = root
    · have equal : .reference cell = value := by simpa [same] using read
      exact ⟨cell, [], equal.symm, by simpa [same] using frame.2.trans cellRole, frame.1.trans cellHeap⟩
    · simp [same] at read

theorem childRegistry_afterAllocation {before after : OwnedHeap} {receiver : Value}
    {address : Nat} {role : StorageRole} {object : Object}
    (live : StorageLive before) (registry : ChildCellRegistry before receiver)
    (run : allocateOwned before address role object = some after) : ChildCellRegistry after receiver := by
  obtain ⟨dictionary, entries, order, equal, dictHeap, dictRole⟩ := registry.dictionary
  have dictFrame := allocateOwned_old_frame live dictRole run
  refine ⟨⟨dictionary, entries, order, equal, dictFrame.1.trans dictHeap, dictFrame.2.trans dictRole⟩, ?_⟩
  intro node value read
  have lookupFrame : readSubscript after.heap receiver (.integer node) =
      readSubscript before.heap receiver (.integer node) := by simp only [equal, readSubscript, dictFrame.1]
  rw [lookupFrame] at read
  obtain ⟨cell, values, valueEqual, cellRole, cellHeap⟩ := registry.cells node value read
  have cellFrame := allocateOwned_old_frame live cellRole run
  exact ⟨cell, values, valueEqual, cellFrame.2.trans cellRole, cellFrame.1.trans cellHeap⟩

theorem childRegistry_afterCellStore {before : OwnedHeap} {heapAfter : Heap} {receiver : Value}
    {node : Int} {address : Nat} {values : List Value}
    (registry : ChildCellRegistry before receiver)
    (newRole : before.owners address = some (.childList node))
    (newArray : before.heap address = some (.array values))
    (run : dictionaryWrite before.heap receiver node (.reference address) = some heapAfter) :
    ChildCellRegistry ⟨heapAfter, before.owners⟩ receiver := by
  obtain ⟨dictionary, entries, order, equal, dictHeap, dictRole⟩ := registry.dictionary
  have run' := run
  rw [equal] at run'
  have afterRead := dictionaryWrite_dictionary _ _ _ _ _ _ _ dictHeap run'
  refine ⟨⟨dictionary, _, _, equal, afterRead, dictRole⟩, ?_⟩
  intro key value read
  have lookup : (if key = node then some (.reference address) else entries key) = some value := by
    simpa only [equal, readSubscript, afterRead] using read
  by_cases same : key = node
  · have valueEqual : .reference address = value := by simpa [same] using lookup
    exact ⟨address, values, valueEqual.symm, by simpa [same] using newRole,
      (dictionaryWrite_array_frame newArray run).trans newArray⟩
  · have oldRead : readSubscript before.heap receiver (.integer key) = some value := by
      simpa [equal, readSubscript, dictHeap, same] using lookup
    obtain ⟨cell, cellValues, valueEqual, cellRole, cellHeap⟩ := registry.cells key value oldRead
    exact ⟨cell, cellValues, valueEqual, cellRole,
      (dictionaryWrite_array_frame cellHeap run).trans cellHeap⟩

theorem ownedChildCellStore_registry {before after : OwnedHeap} {receiver : Value}
    {node : Int} {address : Nat} {values : List Value} (live : StorageLive before)
    (registry : ChildCellRegistry before receiver)
    (run : OwnedArrayStoreRun before receiver node address (.childList node) values after) :
    ChildCellRegistry after receiver ∧ StorageLive after := by
  cases run with
  | store allocate assign =>
    have current := childRegistry_afterAllocation live registry allocate
    have newCell := allocateOwned_new_role allocate
    exact ⟨childRegistry_afterCellStore current newCell.1 newCell.2 assign,
      dictionaryWrite_storageLive (allocateOwned_live live allocate) assign⟩

theorem arrayMutation_array {heap after : Heap} {address : Nat} {values : List Value}
    (run : ArrayMutation heap after) (read : heap address = some (.array values)) :
    ∃ newValues, after address = some (.array newValues) := by
  cases run with
  | @change mutated old next oldRead =>
    by_cases same : address = mutated
    · exact ⟨next, by simp [replaceObject, same]⟩
    · exact ⟨values, by simpa [replaceObject, same] using read⟩

theorem childRegistry_afterArray {before : OwnedHeap} {after : Heap} {receiver : Value}
    (registry : ChildCellRegistry before receiver) (run : ArrayMutation before.heap after) :
    ChildCellRegistry ⟨after, before.owners⟩ receiver := by
  obtain ⟨dictionary, entries, order, equal, dictHeap, dictRole⟩ := registry.dictionary
  have frame := arrayMutation_dictionary _ _ run _ _ _ dictHeap
  refine ⟨⟨dictionary, entries, order, equal, frame.trans dictHeap, dictRole⟩, ?_⟩
  intro node value read
  have lookupFrame : readSubscript after receiver (.integer node) = readSubscript before.heap receiver (.integer node) := by
    simp only [equal, readSubscript, frame]
  rw [lookupFrame] at read
  obtain ⟨cell, values, valueEqual, cellRole, cellHeap⟩ := registry.cells node value read
  obtain ⟨newValues, newHeap⟩ := arrayMutation_array run cellHeap
  exact ⟨cell, newValues, valueEqual, cellRole, newHeap⟩

theorem childRegistry_afterOtherDictionary {before : OwnedHeap} {after : Heap} {receiver : Value}
    {address : Nat} {role : StorageRole} {key : Int} {value : Value}
    (registry : ChildCellRegistry before receiver) (owned : before.owners address = some role)
    (different : .childDictionary ≠ role)
    (run : dictionaryWrite before.heap (.reference address) key value = some after) :
    ChildCellRegistry ⟨after, before.owners⟩ receiver := by
  obtain ⟨dictionary, entries, order, equal, dictHeap, dictRole⟩ := registry.dictionary
  have frame := dictionaryWrite_other_owner_frame owned dictRole different run
  refine ⟨⟨dictionary, entries, order, equal, frame.trans dictHeap, dictRole⟩, ?_⟩
  intro node cell read
  have lookupFrame : readSubscript after receiver (.integer node) = readSubscript before.heap receiver (.integer node) := by
    simp only [equal, readSubscript, frame]
  rw [lookupFrame] at read
  obtain ⟨cellAddress, values, valueEqual, cellRole, cellHeap⟩ := registry.cells node cell read
  exact ⟨cellAddress, values, valueEqual, cellRole, (dictionaryWrite_array_frame cellHeap run).trans cellHeap⟩

inductive ChildRegistryRun (receiver : Value) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : ChildRegistryRun receiver state state
  | store {before middle after : OwnedHeap} {node : Int} {address : Nat} {values : List Value}
      (head : OwnedArrayStoreRun before receiver node address (.childList node) values middle)
      (tail : ChildRegistryRun receiver middle after) : ChildRegistryRun receiver before after
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (head : allocateOwned before address role object = some middle)
      (tail : ChildRegistryRun receiver middle after) : ChildRegistryRun receiver before after
  | array {before after : OwnedHeap} {middle : Heap} (head : ArrayMutation before.heap middle)
      (tail : ChildRegistryRun receiver ⟨middle, before.owners⟩ after) : ChildRegistryRun receiver before after
  | dictionary {before after : OwnedHeap} {middle : Heap} {address : Nat} {role : StorageRole}
      {key : Int} {value : Value} (owned : before.owners address = some role)
      (different : .childDictionary ≠ role)
      (head : dictionaryWrite before.heap (.reference address) key value = some middle)
      (tail : ChildRegistryRun receiver ⟨middle, before.owners⟩ after) : ChildRegistryRun receiver before after

theorem childRegistryRun_preserves {before after : OwnedHeap} {receiver : Value}
    (live : StorageLive before) (registry : ChildCellRegistry before receiver)
    (run : ChildRegistryRun receiver before after) : ChildCellRegistry after receiver ∧ StorageLive after := by
  induction run with
  | done => exact ⟨registry, live⟩
  | store head tail ih =>
    obtain ⟨next, nextLive⟩ := ownedChildCellStore_registry live registry head
    exact ih nextLive next
  | allocate head tail ih => exact ih (allocateOwned_live live head) (childRegistry_afterAllocation live registry head)
  | array head tail ih => exact ih (arrayMutation_storageLive live head) (childRegistry_afterArray registry head)
  | dictionary owned different head tail ih =>
    exact ih (dictionaryWrite_storageLive live head) (childRegistry_afterOtherDictionary registry owned different head)

theorem sourceChildConstruction_registry {heap : Heap} {middle after : OwnedHeap}
    {root : Int} {cell dictionary : Nat}
    (initial : RootChildDictionaryRun (unownedHeap heap) root cell dictionary middle)
    (run : ChildRegistryRun (.reference dictionary) middle after) :
    ChildCellRegistry after (.reference dictionary) ∧ StorageLive after := by
  obtain ⟨registry, live⟩ := rootChildDictionary_registry (storageLive_unowned heap) initial
  exact childRegistryRun_preserves live registry run


universe u
variable {N : Type u}

theorem childMemory_from_registry {state : OwnedHeap} {layout : ChildLayout N}
    {children : N → List Value} (registry : ChildCellRegistry state (.reference layout.dictionary))
    (fieldRead : readAttribute state.heap (.reference layout.tree) "succ" = some (.reference layout.dictionary))
    (cellRead : ∀ node, readSubscript state.heap (.reference layout.dictionary) (.integer (layout.label node)) =
      some (.reference (layout.cell node)))
    (contents : ∀ node, state.heap (layout.cell node) = some (.array (children node)))
    (treeOwner : state.owners layout.tree = some .treeAttributes) :
    ChildMemory state.owners state.heap layout children := by
  obtain ⟨dictionary, entries, order, equal, dictHeap, dictRole⟩ := registry.dictionary
  have same : layout.dictionary = dictionary := Value.reference.inj equal
  refine { fieldRead := fieldRead, dictionaryTyped := ⟨entries, order, by simpa [same] using dictHeap⟩
           cellRead := cellRead, arrays := contents, treeOwned := treeOwner
           dictionaryOwned := by simpa [same] using dictRole, cellsOwned := ?_ }
  intro node
  obtain ⟨address, values, valueEqual, role, array⟩ := registry.cells _ _ (cellRead node)
  have addressEqual : layout.cell node = address := Value.reference.inj valueEqual
  simpa [addressEqual] using role

theorem sourceChildConstruction_memory {before middle after : OwnedHeap}
    {root : Int} {cell dictionary : Nat} {layout : ChildLayout N} {children : N → List Value}
    (live : StorageLive before)
    (initial : RootChildDictionaryRun before root cell dictionary middle)
    (run : ChildRegistryRun (.reference dictionary) middle after)
    (dictionaryEqual : layout.dictionary = dictionary)
    (fieldRead : readAttribute after.heap (.reference layout.tree) "succ" = some (.reference layout.dictionary))
    (cellRead : ∀ node, readSubscript after.heap (.reference layout.dictionary) (.integer (layout.label node)) =
      some (.reference (layout.cell node)))
    (contents : ∀ node, after.heap (layout.cell node) = some (.array (children node)))
    (treeOwner : after.owners layout.tree = some .treeAttributes) :
    ChildMemory after.owners after.heap layout children := by
  obtain ⟨initialRegistry, initialLive⟩ := rootChildDictionary_registry live initial
  have registry := (childRegistryRun_preserves initialLive initialRegistry run).1
  rw [← dictionaryEqual] at registry
  exact childMemory_from_registry registry fieldRead cellRead contents treeOwner

end LNF.Reducible.DfsD3
