module

public import LNF.Reducible.SourceDfsConstructorHistory

public section

/-! Parent/reverse dictionary typing from construction through the supported
    history. Arbitrary normal dictionary replacement preserves the object type,
    without asserting correct contents. No current typing certificate is needed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dictionaryType_allocate {before after : OwnedHeap} {dictionary address : Nat} {role : StorageRole} {object : Object}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : allocateOwned before address role object = some after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  obtain ⟨entries, order, read⟩ := typed
  exact ⟨entries, order, (allocateOwned_existingObjects run _ _ read).trans read⟩

theorem dictionaryType_dictionaryMutation {heap after : Heap} {dictionary : Nat}
    (typed : ∃ entries order, heap dictionary = some (.dictionary entries order))
    (run : DictionaryMutation heap after) : ∃ entries order, after dictionary = some (.dictionary entries order) := by
  obtain ⟨entries, order, read⟩ := typed
  cases run with
  | @change address values next oldOrder nextOrder actual =>
    by_cases same : dictionary = address
    · exact ⟨next, nextOrder, by simp [replaceObject, same]⟩
    · exact ⟨entries, order, (replaceObject_other _ _ _ _ same).trans read⟩

theorem dictionaryType_arrayMutation {heap after : Heap} {dictionary : Nat}
    (typed : ∃ entries order, heap dictionary = some (.dictionary entries order))
    (run : ArrayMutation heap after) : ∃ entries order, after dictionary = some (.dictionary entries order) := by
  obtain ⟨entries, order, read⟩ := typed
  exact ⟨entries, order, (arrayMutation_dictionary _ _ run _ _ _ read).trans read⟩

theorem dictionaryType_ownedArrayStore {before after : OwnedHeap} {dictionary : Nat} {receiver : Value} {key : Int}
    {address : Nat} {role : StorageRole} {values : List Value}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : OwnedArrayStoreRun before receiver key address role values after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  cases run with
  | store allocate assign =>
    exact dictionaryType_dictionaryMutation (dictionaryType_allocate typed allocate) (dictionaryWrite_dictionaryMutation assign)

theorem dictionaryType_ownedArrayCopy {before after : OwnedHeap} {dictionary : Nat} {source receiver : Value} {key : Int}
    {address : Nat} {role : StorageRole}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : OwnedArrayCopyStoreRun before source receiver key address role after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  obtain ⟨_, _, _, _, store⟩ := ownedArrayCopyStore_forget run
  exact dictionaryType_ownedArrayStore typed store

theorem jointBackendHistory_dictionaryType {before after : OwnedHeap} {tree children intervals reverse dictionary : Nat}
    (typed : ∃ entries order, before.heap dictionary = some (.dictionary entries order))
    (run : JointBackendHistory tree children intervals reverse before after) :
    ∃ entries order, after.heap dictionary = some (.dictionary entries order) := by
  induction run with
  | done => exact typed
  | allocate head tail ih => exact ih (dictionaryType_allocate typed head)
  | childStore head tail ih => exact ih (dictionaryType_ownedArrayStore typed head)
  | intervalStore head tail ih => exact ih (dictionaryType_ownedArrayStore typed head)
  | childCopy head tail ih => exact ih (dictionaryType_ownedArrayCopy typed head)
  | intervalCopy head tail ih => exact ih (dictionaryType_ownedArrayCopy typed head)
  | array head tail ih => exact ih (dictionaryType_arrayMutation typed head)
  | childClear head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryClear_mutation head))
  | intervalClear head tail ih => exact ih (dictionaryType_dictionaryMutation typed (dictionaryClear_mutation head))
  | auxiliaryDictionary head tail ih =>
    cases head with
    | change actual owned allowed => exact ih (dictionaryType_dictionaryMutation typed (.change actual))

theorem sourceBackendSeed_dictionaryTypes {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  cases run with
  | @seed constructed finalState constructor clock =>
    have parent := (sourceTreeConstructor_payloads constructor).2.2.1
    have parentType : ∃ entries order, constructed.heap layout.parents = some (.dictionary entries order) := ⟨_, _, parent⟩
    cases clock with
    | dictionaries interval rev =>
      exact ⟨dictionaryType_allocate (dictionaryType_allocate parentType interval) rev,
        ⟨(fun _ => none), [], (allocateOwned_new_role rev).2⟩⟩

theorem sourceBackendHistory_dictionaryTypes {before constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse before constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed after) :
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap reverse = some (.dictionary entries order)) := by
  obtain ⟨parent, rev⟩ := sourceBackendSeed_dictionaryTypes seed
  exact ⟨jointBackendHistory_dictionaryType parent history, jointBackendHistory_dictionaryType rev history⟩

theorem sourceDefaultBackendHistory_levelTyped {before constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check : Bool} {intervals reverse : Nat}
    (seed : SourceBackendSeedRun layout root check false intervals reverse before constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed after) :
    LevelDictionaryTyped after.heap (.reference layout.tree) := by
  intro receiver read
  have absent : readAttribute after.heap (.reference layout.tree) "level" = none := by
    rw [sourceBackendHistory_attributeRead seed history]
    simp [constructorAttributes, attributePut]
  rw [absent] at read
  cases read

end LNF.Reducible.DfsD3
