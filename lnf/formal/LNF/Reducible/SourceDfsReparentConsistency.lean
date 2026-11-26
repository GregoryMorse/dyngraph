module

public import LNF.Reducible.SourceDfsReparentChildren

public section

/-! Child/parent consistency is derived for the exact source-produced ordered
    list transforms. The ordinary current lists are duplicate-free; this is
    necessary because list.remove erases the FIRST occurrence, not all copies.
    No correct after-parent/children or unchanged after-state is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

@[expose] def EncodedChildConsistency (layout : ChildLayout N) (parent : N → Option N)
    (children : N → List Value) : Prop :=
  ∀ source target, .integer (layout.label target) ∈ children source → parent target = some source

@[expose] def UniqueChildLists (children : N → List Value) : Prop := ∀ node, (children node).Nodup

@[expose] def changedParent [DecidableEq N] (parent : N → Option N) (target source : N) : N → Option N :=
  fun node => if node = target then some source else parent node

theorem unique_append_value (values : List Value) (value : Value) (unique : values.Nodup)
    (absent : value ∉ values) : (values ++ [value]).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨unique, by simp, ?_⟩
  intro first member second singleton
  have same : second = value := by simpa using singleton
  subst second
  intro equal
  exact absent (equal ▸ member)

theorem changedChildren_unique [DecidableEq N] {children : N → List Value}
    (unique : UniqueChildLists children) (target : N) (values : List Value) (newUnique : values.Nodup) :
    UniqueChildLists (changedChildren children target values) := by
  intro node
  by_cases same : node = target
  · simpa [changedChildren, same] using newUnique
  · simpa [changedChildren, same] using unique node

theorem removeCoreChildren_unique [DecidableEq N] {layout : ChildLayout N}
    {parent : N → Option N} {children : N → List Value}
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root source target : N) (oldParent : parent target = some source) :
    UniqueChildLists (removeCoreChildren layout children root source target) := by
  by_cases same : source = root
  · simpa [removeCoreChildren, same] using unique
  · have absent : .integer (layout.label target) ∉ children root := by
      intro member
      have equal := Option.some.inj (oldParent.symm.trans (consistent root target member))
      exact same equal
    have first := changedChildren_unique unique root _ (unique_append_value _ _ (unique root) absent)
    have last := changedChildren_unique first source
      ((changedChildren children root (children root ++ [.integer (layout.label target)]) source).erase
        (.integer (layout.label target)))
      (List.Nodup.erase (.integer (layout.label target)) (first source))
    simpa [removeCoreChildren, same] using last

theorem removeCoreChildren_consistent [DecidableEq N] {layout : ChildLayout N}
    {parent : N → Option N} {children : N → List Value}
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root source target : N) (oldParent : parent target = some source) :
    EncodedChildConsistency layout (changedParent parent target root)
      (removeCoreChildren layout children root source target) := by
  intro node child member
  by_cases virtual : source = root
  · have before : .integer (layout.label child) ∈ children node := by
      simpa [removeCoreChildren, virtual] using member
    by_cases targetCase : child = target
    · subst child
      have rootParent : parent target = some root := by simpa [virtual] using oldParent
      have same : root = node := Option.some.inj (rootParent.symm.trans (consistent node target before))
      simp [changedParent, same]
    · simpa [changedParent, targetCase] using consistent node child before
  · by_cases atSource : node = source
    · subst node
      have erased : .integer (layout.label child) ∈ (children source).erase (.integer (layout.label target)) := by
        simpa [removeCoreChildren, virtual, changedChildren] using member
      have details := (unique source).mem_erase_iff.mp erased
      have different : child ≠ target := by intro equal; exact details.1 (by simp [equal])
      simpa [changedParent, different] using consistent source child details.2
    · by_cases atRoot : node = root
      · subst node
        have appended : .integer (layout.label child) ∈ children root ++ [.integer (layout.label target)] := by
          simpa [removeCoreChildren, virtual, changedChildren, Ne.symm virtual] using member
        by_cases targetCase : child = target
        · simp [changedParent, targetCase]
        · have before : .integer (layout.label child) ∈ children root := by
            rcases List.mem_append.mp appended with before | added
            · exact before
            · have same : child = target := layout.label_injective (Value.integer.inj (by simpa using added))
              exact False.elim (targetCase same)
          simpa [changedParent, targetCase] using consistent root child before
      · have before : .integer (layout.label child) ∈ children node := by
          simpa [removeCoreChildren, virtual, changedChildren, atSource, atRoot] using member
        have targetCase : child ≠ target := by
          intro equal
          subst child
          have same := Option.some.inj (oldParent.symm.trans (consistent node target before))
          exact atSource same.symm
        simpa [changedParent, targetCase] using consistent node child before

theorem addCoreChildren_consistent [DecidableEq N] {layout : ChildLayout N}
    {parent : N → Option N} {children : N → List Value}
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root source target : N) (unparented : parent target = some root) :
    EncodedChildConsistency layout (changedParent parent target source)
      (addCoreChildren layout children root source target) := by
  intro node child member
  by_cases virtual : source = root
  · have before : .integer (layout.label child) ∈ children node := by
      simpa [addCoreChildren, virtual] using member
    by_cases targetCase : child = target
    · subst child
      have same := Option.some.inj (unparented.symm.trans (consistent node target before))
      simp [changedParent, virtual, same]
    · simpa [changedParent, targetCase] using consistent node child before
  · by_cases atSource : node = source
    · subst node
      have appended : .integer (layout.label child) ∈ children source ++ [.integer (layout.label target)] := by
        simpa [addCoreChildren, virtual, changedChildren] using member
      by_cases targetCase : child = target
      · simp [changedParent, targetCase]
      · have before : .integer (layout.label child) ∈ children source := by
          rcases List.mem_append.mp appended with before | added
          · exact before
          · have same : child = target := layout.label_injective (Value.integer.inj (by simpa using added))
            exact False.elim (targetCase same)
        simpa [changedParent, targetCase] using consistent source child before
    · by_cases atRoot : node = root
      · subst node
        have erased : .integer (layout.label child) ∈ (children root).erase (.integer (layout.label target)) := by
          simpa [addCoreChildren, virtual, changedChildren, Ne.symm virtual] using member
        have details := (unique root).mem_erase_iff.mp erased
        have different : child ≠ target := by intro equal; exact details.1 (by simp [equal])
        simpa [changedParent, different] using consistent root child details.2
      · have before : .integer (layout.label child) ∈ children node := by
          simpa [addCoreChildren, virtual, changedChildren, atSource, atRoot] using member
        have targetCase : child ≠ target := by
          intro equal
          subst child
          have same := Option.some.inj (unparented.symm.trans (consistent node target before))
          exact atRoot same.symm
        simpa [changedParent, targetCase] using consistent node child before

theorem addCoreChildren_unique [DecidableEq N] {layout : ChildLayout N}
    {parent : N → Option N} {children : N → List Value}
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root source target : N) (unparented : parent target = some root) :
    UniqueChildLists (addCoreChildren layout children root source target) := by
  by_cases same : source = root
  · simpa [addCoreChildren, same] using unique
  · have absent : .integer (layout.label target) ∉ children source := by
      intro member
      have equal := Option.some.inj (unparented.symm.trans (consistent source target member))
      exact same equal.symm
    have first := changedChildren_unique unique root
      ((children root).erase (.integer (layout.label target)))
      (List.Nodup.erase (.integer (layout.label target)) (unique root))
    have absentAfter : .integer (layout.label target) ∉ changedChildren children root
        ((children root).erase (.integer (layout.label target))) source := by
      simpa [changedChildren, same] using absent
    have last := changedChildren_unique first source _ (unique_append_value _ _ (first source) absentAfter)
    simpa [addCoreChildren, same] using last

theorem changedParent_overwrite [DecidableEq N] (parent : N → Option N) (target first last : N) :
    changedParent (changedParent parent target first) target last = changedParent parent target last := by
  funext node
  by_cases same : node = target <;> simp [changedParent, same]

theorem initialReparent_children_consistent [DecidableEq N] {layout : ChildLayout N}
    {parent : N → Option N} {children : N → List Value}
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root oldParent source target : N) (parentRead : parent target = some oldParent) :
    EncodedChildConsistency layout (changedParent parent target source)
      (initialReparentChildren layout children root oldParent source target) ∧
    UniqueChildLists (initialReparentChildren layout children root oldParent source target) := by
  have middleConsistent := removeCoreChildren_consistent consistent unique root oldParent target parentRead
  have middleUnique := removeCoreChildren_unique consistent unique root oldParent target parentRead
  have rootParent : changedParent parent target root target = some root := by simp [changedParent]
  have afterConsistent := addCoreChildren_consistent middleConsistent middleUnique root source target rootParent
  have afterUnique := addCoreChildren_unique middleConsistent middleUnique root source target rootParent
  exact ⟨by simpa [initialReparentChildren, changedParent_overwrite] using afterConsistent,
    by simpa [initialReparentChildren] using afterUnique⟩

theorem initialReparent_heap_childConsistency [DecidableEq N] {owners : StorageOwners}
    {heap detached after : Heap} {layout : ChildLayout N} {parent : N → Option N}
    {children : N → List Value} (memory : ChildMemory owners heap layout children)
    (consistent : EncodedChildConsistency layout parent children) (unique : UniqueChildLists children)
    (root oldParent source target : N) (parentRead : parent target = some oldParent)
    (rootOwner : FieldStorageOwner owners heap (.reference layout.tree) "root_succ" .rootChildren)
    (parentOwner : FieldStorageOwner owners heap (.reference layout.tree) "pred" .parentDictionary)
    (levelOwner : FieldStorageOwner owners heap (.reference layout.tree) "level" .levelDictionary)
    (remove : TreeRemoveWriteRun heap (.reference layout.tree) (layout.label oldParent) (layout.label target)
      (layout.label root) detached)
    (add : TreeAddWriteRun detached (.reference layout.tree) (layout.label source) (layout.label target)
      (layout.label root) after) :
    ChildMemory owners after layout (initialReparentChildren layout children root oldParent source target) ∧
    EncodedChildConsistency layout (changedParent parent target source)
      (initialReparentChildren layout children root oldParent source target) ∧
    UniqueChildLists (initialReparentChildren layout children root oldParent source target) :=
  ⟨initialReparent_childMemory memory root oldParent source target rootOwner parentOwner levelOwner remove add,
    initialReparent_children_consistent consistent unique root oldParent source target parentRead⟩

end LNF.Reducible.DfsD3
