module

public import LNF.Reducible.SourceDfsJointOuter

public section

/-! Exact attribute values (including absent level) from literal constructor
    writes. Allocations frame existing objects by freshness, without owners or
    a requested after payload. Initial dictionary contents are separate below. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def attributePut (entries : String → Option Value) (name : String) (value : Value) : String → Option Value :=
  fun current => if current = name then some value else entries current

@[expose] def constructorAttributes (layout : TreeConstructorLayout) (root : Int) (check depth : Bool) : String → Option Value :=
  let rooted := attributePut (fun _ => none) "virtual_root" (.integer root)
  let succeeded := attributePut rooted "succ" (.reference layout.successors)
  let parented := attributePut succeeded "pred" (.reference layout.parents)
  let leveled := if depth then attributePut parented "level" (.reference layout.levels) else parented
  let checked := attributePut leveled "check_validity" (.boolean check)
  let flagged := attributePut checked "use_depth" (.boolean depth)
  attributePut flagged "root_succ" (.reference layout.rootChildren)

theorem treeAttributes_allocate {before after : OwnedHeap} {tree address : Nat} {role : StorageRole} {object : Object}
    {entries : String → Option Value}
    (view : ∃ order, before.heap tree = some (.attributes entries order))
    (run : allocateOwned before address role object = some after) :
    ∃ order, after.heap tree = some (.attributes entries order) := by
  obtain ⟨order, typed⟩ := view
  exact ⟨order, (allocateOwned_existingObjects run tree _ typed).trans typed⟩

theorem treeAttributes_assign {before after : OwnedHeap} {tree : Nat} {entries : String → Option Value}
    {name : String} {value : Value} (view : ∃ order, before.heap tree = some (.attributes entries order))
    (run : ownedTreeAttributeAssign before tree name value = some after) :
    ∃ order, after.heap tree = some (.attributes (attributePut entries name value) order) := by
  obtain ⟨order, typed⟩ := view
  have result := treeAttributeAssign_result typed (ownedTreeAttributeAssign_heapRun run)
  refine ⟨(if entries name = none then order ++ [name] else order), ?_⟩
  rw [result]
  exact replaceObject_at _ _ _

theorem rootChildDictionary_attributes {before after : OwnedHeap} {root : Int} {cell dictionary tree : Nat}
    {entries : String → Option Value} (view : ∃ order, before.heap tree = some (.attributes entries order))
    (run : RootChildDictionaryRun before root cell dictionary after) :
    ∃ order, after.heap tree = some (.attributes entries order) := by
  cases run with
  | create list dict => exact treeAttributes_allocate (treeAttributes_allocate view list) dict

theorem treeOptionalLevel_attributes {before after : OwnedHeap} {tree levels : Nat} {root : Int} {depth : Bool}
    {entries : String → Option Value} (view : ∃ order, before.heap tree = some (.attributes entries order))
    (run : TreeOptionalLevelRun tree levels root depth before after) :
    ∃ order, after.heap tree = some (.attributes
      (if depth then attributePut entries "level" (.reference levels) else entries) order) := by
  cases run with
  | disabled => exact view
  | enabled allocate assign => exact treeAttributes_assign (treeAttributes_allocate view allocate) assign

theorem sourceTreeConstructor_attributes {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (run : SourceTreeConstructorRun layout root check depth before after) :
    ∃ order, after.heap layout.tree = some (.attributes (constructorAttributes layout root check depth) order) := by
  cases run with
  | @create self rootedState childState parentState succeededState predicatedState leveledState checkedState flaggedState listedState finalState allocateSelf virtualRoot childRhs parentRhs successorField parentField level checkField depthField rootList rootField =>
    have selfView : ∃ order, self.heap layout.tree = some (.attributes (fun _ => none) order) := ⟨[], (allocateOwned_new_role allocateSelf).2⟩
    have rooted := treeAttributes_assign selfView virtualRoot
    have children := rootChildDictionary_attributes rooted childRhs
    have parented := treeAttributes_allocate children parentRhs
    have succeeded := treeAttributes_assign parented successorField
    have predicated := treeAttributes_assign succeeded parentField
    have leveled := treeOptionalLevel_attributes predicated level
    have checked := treeAttributes_assign leveled checkField
    have flagged := treeAttributes_assign checked depthField
    have listed := treeAttributes_allocate flagged rootList
    exact treeAttributes_assign listed rootField

theorem sourceTreeConstructor_attributeRead {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (run : SourceTreeConstructorRun layout root check depth before after) (name : String) :
    readAttribute after.heap (.reference layout.tree) name = constructorAttributes layout root check depth name := by
  obtain ⟨order, typed⟩ := sourceTreeConstructor_attributes run
  simp [readAttribute, typed]

theorem sourceTreeConstructor_scalars {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (run : SourceTreeConstructorRun layout root check depth before after) :
    readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer root) ∧
    readAttribute after.heap (.reference layout.tree) "check_validity" = some (.boolean check) ∧
    readAttribute after.heap (.reference layout.tree) "use_depth" = some (.boolean depth) := by
  simp only [sourceTreeConstructor_attributeRead run]
  cases depth <;> simp [constructorAttributes, attributePut]

theorem sourceTreeConstructor_pointerReads {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (run : SourceTreeConstructorRun layout root check depth before after) :
    readAttribute after.heap (.reference layout.tree) "succ" = some (.reference layout.successors) ∧
    readAttribute after.heap (.reference layout.tree) "pred" = some (.reference layout.parents) ∧
    readAttribute after.heap (.reference layout.tree) "root_succ" = some (.reference layout.rootChildren) ∧
    readAttribute after.heap (.reference layout.tree) "level" = if depth then some (.reference layout.levels) else none := by
  simp only [sourceTreeConstructor_attributeRead run]
  cases depth <;> simp [constructorAttributes, attributePut]

theorem sourceTreeConstructor_otherAbsent {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} (run : SourceTreeConstructorRun layout root check depth before after) (name : String)
    (absent : name ∉ treeFields) : readAttribute after.heap (.reference layout.tree) name = none := by
  simp [treeFields, List.mem_cons, List.mem_singleton, not_or] at absent
  rcases absent with ⟨a,b,c,d,e,f,g⟩
  rw [sourceTreeConstructor_attributeRead run]
  cases depth <;> simp [constructorAttributes, attributePut, a,b,c,d,e,f,g]

end LNF.Reducible.DfsD3
