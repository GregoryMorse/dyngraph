module

public import LNF.Reducible.SourceDfsConstructorPayload

public section

/-! Exact original Tree attribute object carried through the supported joint
    mutation/restore history. Contents of mutable containers are not claimed
    invariant; root, flags, pointers and field absence are derived from source. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem dictionaryMutation_attributeObjectFrame {heap after : Heap} {tree : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : heap tree = some (.attributes entries order)) (run : DictionaryMutation heap after) :
    after tree = heap tree := by
  cases run with
  | @change address values next oldOrder nextOrder dictionary =>
    apply replaceObject_other
    intro same
    rw [same, dictionary] at typed
    cases typed

theorem ownedArrayStore_attributeObjectFrame {before after : OwnedHeap} {tree : Nat}
    {entries : String → Option Value} {order : List String} {dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole} {values : List Value}
    (typed : before.heap tree = some (.attributes entries order))
    (run : OwnedArrayStoreRun before dictionary key address role values after) :
    after.heap tree = before.heap tree := by
  cases run with
  | store allocate assign =>
    have frame := allocateOwned_existingObjects allocate tree _ typed
    exact (dictionaryMutation_attributeObjectFrame (frame.trans typed) (dictionaryWrite_dictionaryMutation assign)).trans frame

theorem ownedArrayCopyStore_attributeObjectFrame {before after : OwnedHeap} {tree : Nat}
    {entries : String → Option Value} {order : List String} {source dictionary : Value} {key : Int}
    {address : Nat} {role : StorageRole} (typed : before.heap tree = some (.attributes entries order))
    (run : OwnedArrayCopyStoreRun before source dictionary key address role after) :
    after.heap tree = before.heap tree := by
  obtain ⟨_, _, _, _, store⟩ := ownedArrayCopyStore_forget run
  exact ownedArrayStore_attributeObjectFrame typed store

theorem jointBackendHistory_attributeObjectFrame {before after : OwnedHeap} {tree children intervals reverse : Nat}
    {entries : String → Option Value} {order : List String}
    (typed : before.heap tree = some (.attributes entries order))
    (run : JointBackendHistory tree children intervals reverse before after) : after.heap tree = before.heap tree := by
  induction run with
  | done => rfl
  | allocate head tail ih =>
    have frame := allocateOwned_existingObjects head tree _ typed
    exact (ih (frame.trans typed)).trans frame
  | childStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | intervalStore head tail ih =>
    have frame := ownedArrayStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | childCopy head tail ih =>
    have frame := ownedArrayCopyStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | intervalCopy head tail ih =>
    have frame := ownedArrayCopyStore_attributeObjectFrame typed head
    exact (ih (frame.trans typed)).trans frame
  | array head tail ih =>
    have frame := arrayMutation_attributes _ _ head _ _ _ typed
    exact (ih (frame.trans typed)).trans frame
  | childClear head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryClear_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | intervalClear head tail ih =>
    have frame := dictionaryMutation_attributeObjectFrame typed (dictionaryClear_mutation head)
    exact (ih (frame.trans typed)).trans frame
  | auxiliaryDictionary head tail ih =>
    cases head with
    | @change address role oldValues next oldOrder nextOrder dictionary owned allowed =>
      have frame := dictionaryMutation_attributeObjectFrame typed
        (DictionaryMutation.change (next := next) (nextOrder := nextOrder) dictionary)
      exact (ih (frame.trans typed)).trans frame

theorem sourceBackendSeed_attributes {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (run : SourceBackendSeedRun layout root check depth intervals reverse before after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout root check depth) order) := by
  cases run with
  | seed constructor clock =>
    have view := sourceTreeConstructor_attributes constructor
    cases clock with
    | dictionaries interval rev => exact treeAttributes_allocate (treeAttributes_allocate view interval) rev

theorem sourceBackendHistory_attributes {before constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse before constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout root check depth) order) := by
  obtain ⟨order, typed⟩ := sourceBackendSeed_attributes seed
  exact ⟨order, (jointBackendHistory_attributeObjectFrame typed history).trans typed⟩

theorem sourceBackendHistory_attributeRead {before constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse before constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed after) (name : String) :
    readAttribute after.heap (.reference layout.tree) name = constructorAttributes layout root check depth name := by
  obtain ⟨order, typed⟩ := sourceBackendHistory_attributes seed history
  simp [readAttribute, typed]

theorem sourceBackendHistory_scalars {before constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse : Nat}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse before constructed)
    (history : JointBackendHistory layout.tree layout.successors intervals reverse constructed after) :
    readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer root) ∧
    readAttribute after.heap (.reference layout.tree) "check_validity" = some (.boolean check) ∧
    readAttribute after.heap (.reference layout.tree) "use_depth" = some (.boolean depth) ∧
    readAttribute after.heap (.reference layout.tree) "level" = if depth then some (.reference layout.levels) else none := by
  simp only [sourceBackendHistory_attributeRead seed history]
  cases depth <;> simp [constructorAttributes, attributePut]

end LNF.Reducible.DfsD3
