module

public import LNF.Reducible.SourceDfsTreeConstructor

public section

/-! Current Tree field-owner history from actual constructor plus normal object
    mutations. Dictionary replacement includes clear/update/delete, with ANY
    produced contents/order. There is no desired after dictionary or field-owner
    certificate. Full child/clock snapshot/history composition remains separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive DictionaryMutation (heap : Heap) : Heap → Prop where
  | change {address : Nat} {entries next : Int → Option Value} {order nextOrder : List Int}
      (typed : heap address = some (.dictionary entries order)) :
      DictionaryMutation heap (replaceObject heap address (.dictionary next nextOrder))

inductive SetMutation (heap : Heap) : Heap → Prop where
  | change {address : Nat} {values next : List Value} (typed : heap address = some (.set values)) :
      SetMutation heap (replaceObject heap address (.set next))

theorem treeFieldRegistry_heapFrame {before : OwnedHeap} {after : Heap} {tree : Nat}
    (registry : TreeFieldRegistry before tree) (frame : after tree = before.heap tree) :
    TreeFieldRegistry ⟨after, before.owners⟩ tree := by
  obtain ⟨entries, order, typed⟩ := registry.attributes
  refine ⟨registry.owned, ⟨entries, order, frame.trans typed⟩, ?_⟩
  intro name role declared receiver read
  have oldRead : readAttribute before.heap (.reference tree) name = some receiver := by
    simpa only [readAttribute, frame] using read
  exact registry.fields name role declared receiver oldRead

theorem treeFieldRegistry_dictionary {before : OwnedHeap} {after : Heap} {tree : Nat}
    (registry : TreeFieldRegistry before tree) (run : DictionaryMutation before.heap after) :
    TreeFieldRegistry ⟨after, before.owners⟩ tree ∧ (StorageLive before → StorageLive ⟨after, before.owners⟩) := by
  cases run with
  | @change address entries next order nextOrder typed =>
    obtain ⟨attributes, attributeOrder, treeRead⟩ := registry.attributes
    have different : tree ≠ address := by
      intro same
      rw [same, typed] at treeRead
      cases treeRead
    exact ⟨treeFieldRegistry_heapFrame registry (replaceObject_other _ _ _ _ different),
      fun live => replaceObject_storageLive _ _ live⟩

theorem treeFieldRegistry_array {before : OwnedHeap} {after : Heap} {tree : Nat}
    (registry : TreeFieldRegistry before tree) (run : ArrayMutation before.heap after) :
    TreeFieldRegistry ⟨after, before.owners⟩ tree := by
  obtain ⟨entries, order, typed⟩ := registry.attributes
  exact treeFieldRegistry_heapFrame registry (arrayMutation_attributes _ _ run tree entries order typed)

theorem treeFieldRegistry_set {before : OwnedHeap} {after : Heap} {tree : Nat}
    (registry : TreeFieldRegistry before tree) (run : SetMutation before.heap after) :
    TreeFieldRegistry ⟨after, before.owners⟩ tree ∧ (StorageLive before → StorageLive ⟨after, before.owners⟩) := by
  cases run with
  | @change address values next typed =>
    obtain ⟨attributes, order, treeRead⟩ := registry.attributes
    have different : tree ≠ address := by intro same; rw [same, typed] at treeRead; cases treeRead
    exact ⟨treeFieldRegistry_heapFrame registry (replaceObject_other _ _ _ _ different),
      fun live => replaceObject_storageLive _ _ live⟩

theorem dictionaryWrite_dictionaryMutation {heap after : Heap} {receiver : Value} {key : Int} {value : Value}
    (run : dictionaryWrite heap receiver key value = some after) : DictionaryMutation heap after := by
  cases receiver <;> simp [dictionaryWrite] at run
  rename_i address
  cases typed : heap address <;> simp [typed] at run
  rename_i object
  cases object <;> simp at run
  rename_i entries order
  rw [← run]
  exact .change typed

inductive TreeFieldHistory (tree : Nat) : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : TreeFieldHistory tree state state
  | allocate {before middle after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
      (head : allocateOwned before address role object = some middle) (tail : TreeFieldHistory tree middle after) :
      TreeFieldHistory tree before after
  | dictionary {before after : OwnedHeap} {middle : Heap} (head : DictionaryMutation before.heap middle)
      (tail : TreeFieldHistory tree ⟨middle, before.owners⟩ after) : TreeFieldHistory tree before after
  | array {before after : OwnedHeap} {middle : Heap} (head : ArrayMutation before.heap middle)
      (tail : TreeFieldHistory tree ⟨middle, before.owners⟩ after) : TreeFieldHistory tree before after
  | set {before after : OwnedHeap} {middle : Heap} (head : SetMutation before.heap middle)
      (tail : TreeFieldHistory tree ⟨middle, before.owners⟩ after) : TreeFieldHistory tree before after
  | privateField {before after : OwnedHeap} {middle : Heap} {address : Nat} {allocation : Nat} {name : String} {value : Value}
      (owned : before.owners address = some (.privateStorage allocation))
      (head : stringKeyWrite before.heap (.reference address) name value = some middle)
      (tail : TreeFieldHistory tree ⟨middle, before.owners⟩ after) : TreeFieldHistory tree before after

theorem treeFieldHistory_preserves {before after : OwnedHeap} {tree : Nat}
    (live : StorageLive before) (registry : TreeFieldRegistry before tree) (run : TreeFieldHistory tree before after) :
    TreeFieldRegistry after tree ∧ StorageLive after := by
  induction run with
  | done => exact ⟨registry, live⟩
  | allocate head tail ih => exact ih (allocateOwned_live live head) (treeFieldRegistry_allocate live registry head)
  | dictionary head tail ih =>
    obtain ⟨next, nextLive⟩ := treeFieldRegistry_dictionary registry head
    exact ih (nextLive live) next
  | array head tail ih => exact ih (arrayMutation_storageLive live head) (treeFieldRegistry_array registry head)
  | set head tail ih =>
    obtain ⟨next, nextLive⟩ := treeFieldRegistry_set registry head
    exact ih (nextLive live) next
  | @privateField before after middle address allocation name value owned head tail ih =>
    obtain ⟨object, typed⟩ := live address _ owned
    cases object <;> simp [stringKeyWrite, typed] at head
    rename_i entries order
    have different : tree ≠ address := storage_roles_separate before.owners _ _ _ _ registry.owned owned (by simp)
    have result : middle = replaceObject before.heap address (.attributes
        (fun current => if current = name then some value else entries current)
        (if entries name = none then order ++ [name] else order)) := head.symm
    have nextLive : StorageLive ⟨middle, before.owners⟩ := by rw [result]; exact replaceObject_storageLive _ _ live
    have nextRegistry := treeFieldRegistry_heapFrame (after := middle) registry (by simp [result, replaceObject, different])
    exact ih nextLive nextRegistry

theorem sourceTreeConstructor_fieldHistory {heap : Heap} {constructed after : OwnedHeap}
    {layout : TreeConstructorLayout} {root : Int} {check depth : Bool}
    (constructor : SourceTreeConstructorRun layout root check depth (unownedHeap heap) constructed)
    (history : TreeFieldHistory layout.tree constructed after) :
    TreeFieldRegistry after layout.tree ∧ StorageLive after := by
  obtain ⟨registry, live⟩ := sourceTreeConstructor_noOwnerCertificate constructor
  exact treeFieldHistory_preserves live registry history

end LNF.Reducible.DfsD3
