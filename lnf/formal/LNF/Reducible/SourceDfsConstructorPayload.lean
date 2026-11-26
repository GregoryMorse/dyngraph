module

public import LNF.Reducible.SourceDfsConstructorData

public section

/-! Constructor container contents are outputs of literal allocation and field
    stores. Object-type exclusion frames all pre-existing non-attribute objects;
    no role or desired after contents are assumed for these frames. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def ConstructorPayloadFrame (heap after : Heap) : Prop :=
  ∀ address object, heap address = some object → (∀ entries order, object ≠ .attributes entries order) →
    after address = heap address

theorem constructorPayloadFrame_refl (heap : Heap) : ConstructorPayloadFrame heap heap := by
  intro address object typed foreign
  rfl

theorem constructorPayloadFrame_trans {heap middle after : Heap}
    (first : ConstructorPayloadFrame heap middle) (last : ConstructorPayloadFrame middle after) :
    ConstructorPayloadFrame heap after := by
  intro address object typed foreign
  have frame := first address object typed foreign
  exact (last address object (frame.trans typed) foreign).trans frame

theorem constructorPayloadFrame_allocate {before after : OwnedHeap} {address : Nat} {role : StorageRole} {object : Object}
    (run : allocateOwned before address role object = some after) : ConstructorPayloadFrame before.heap after.heap := by
  intro location value typed foreign
  exact allocateOwned_existingObjects run location value typed

theorem constructorPayloadFrame_attribute {before after : OwnedHeap} {tree : Nat} {name : String} {value : Value}
    (run : ownedTreeAttributeAssign before tree name value = some after) : ConstructorPayloadFrame before.heap after.heap := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases read : before.heap tree <;> simp [treeAttributeAssign, read] at actual
  rename_i object
  cases object <;> simp at actual
  rename_i entries order
  have result := treeAttributeAssign_result read (ownedTreeAttributeAssign_heapRun run)
  intro address object typed foreign
  rw [result]
  apply replaceObject_other
  intro same
  rw [same, read] at typed
  exact foreign entries order (Option.some.inj typed).symm

theorem constructorPayloadFrame_optionalLevel {before after : OwnedHeap} {tree levels : Nat} {root : Int} {depth : Bool}
    (run : TreeOptionalLevelRun tree levels root depth before after) : ConstructorPayloadFrame before.heap after.heap := by
  cases run with
  | disabled => exact constructorPayloadFrame_refl _
  | enabled allocate assign =>
    exact constructorPayloadFrame_trans (constructorPayloadFrame_allocate allocate) (constructorPayloadFrame_attribute assign)

theorem rootChildDictionary_payloads {before after : OwnedHeap} {root : Int} {cell dictionary : Nat}
    (run : RootChildDictionaryRun before root cell dictionary after) :
    after.heap cell = some (.array []) ∧
    after.heap dictionary = some (.dictionary (fun key => if key = root then some (.reference cell) else none) [root]) := by
  cases run with
  | create list dict =>
    have cellRead := (allocateOwned_new_role list).2
    exact ⟨(allocateOwned_existingObjects dict _ _ cellRead).trans cellRead, (allocateOwned_new_role dict).2⟩

theorem treeOptionalLevel_payload {before after : OwnedHeap} {tree levels : Nat} {root : Int}
    (run : TreeOptionalLevelRun tree levels root true before after) :
    after.heap levels = some (.dictionary (fun key => if key = root then some (.integer 0) else none) [root]) := by
  cases run with
  | enabled allocate assign =>
    have read := (allocateOwned_new_role allocate).2
    exact (constructorPayloadFrame_attribute assign _ _ read (by intro entries order; simp)).trans read

theorem sourceTreeConstructor_payloads {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (run : SourceTreeConstructorRun layout root check depth before after) :
    after.heap layout.rootCell = some (.array []) ∧
    after.heap layout.successors = some (.dictionary (fun key => if key = root then some (.reference layout.rootCell) else none) [root]) ∧
    after.heap layout.parents = some (.dictionary (fun key => if key = root then some .none else none) [root]) ∧
    after.heap layout.rootChildren = some (.array []) ∧
    (depth = true → after.heap layout.levels = some (.dictionary (fun key => if key = root then some (.integer 0) else none) [root])) := by
  cases run with
  | @create self rooted children parented succeeded predicated leveled checked flagged listed finalState allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
    have last := constructorPayloadFrame_trans (constructorPayloadFrame_attribute checkField)
      (constructorPayloadFrame_trans (constructorPayloadFrame_attribute depthField)
        (constructorPayloadFrame_trans (constructorPayloadFrame_allocate rootList) (constructorPayloadFrame_attribute rootField)))
    have fromParented := constructorPayloadFrame_trans (constructorPayloadFrame_attribute successorField)
      (constructorPayloadFrame_trans (constructorPayloadFrame_attribute parentField)
        (constructorPayloadFrame_trans (constructorPayloadFrame_optionalLevel level) last))
    have fromChildren := constructorPayloadFrame_trans (constructorPayloadFrame_allocate parentRhs) fromParented
    obtain ⟨childArray, childDict⟩ := rootChildDictionary_payloads childRhs
    have parentDict := (allocateOwned_new_role parentRhs).2
    have rootArray := (allocateOwned_new_role rootList).2
    refine ⟨(fromChildren _ _ childArray (by intro entries order; simp)).trans childArray,
      (fromChildren _ _ childDict (by intro entries order; simp)).trans childDict,
      (fromParented _ _ parentDict (by intro entries order; simp)).trans parentDict,
      (constructorPayloadFrame_attribute rootField _ _ rootArray (by intro entries order; simp)).trans rootArray, ?_⟩
    intro enabled
    subst depth
    have levelDict := treeOptionalLevel_payload level
    exact (last _ _ levelDict (by intro entries order; simp)).trans levelDict

theorem sourceTreeConstructor_levelTyped {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (run : SourceTreeConstructorRun layout root check depth before after) :
    LevelDictionaryTyped after.heap (.reference layout.tree) := by
  intro receiver field
  have pointer := (sourceTreeConstructor_pointerReads run).2.2.2
  cases depth with
  | false => simp [pointer] at field
  | true =>
    have equal : receiver = .reference layout.levels := by simpa [pointer] using field.symm
    have typed := (sourceTreeConstructor_payloads run).2.2.2.2 rfl
    refine ⟨layout.levels, _, [root], equal, typed, ?_⟩
    intro key
    by_cases same : key = root <;> simp [same]

end LNF.Reducible.DfsD3
