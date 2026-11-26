module
public import LevelMarkedOrderedColoredSlots

@[expose] public section

/-! Ordered colored slot arrays and ordered pointed blocks are exact
inverse representations. Mandatory mark/child coverage is explicit and
derived from source graphs below; it is not a manuscript range repair. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {marks children : V → Prop} {ret : Option V} {c : Nat}

def LevelOrderedSlotSeedCoverage (labels : Fin c → V → Prop) (marks children : V → Prop) : Prop :=
  ∀ v, marks v ∨ children v → ∃ i, labels i v

abbrev LevelOrderedColoredPointedSlots (V : Type u) (h : V) (marks children : V → Prop) (ret : Option V) (c : Nat) :=
  {data : LevelOrderedPointedSlotData V h c // (∀ i, ret ≠ some (data.val.2 i)) ∧
    LevelOrderedSlotSeedCoverage data.val.1 marks children}

abbrev LevelColoredSlotArray (h : V) (marks children : V → Prop) (ret : Option V) (c : Nat) :=
  {data : Fin c → LevelColoredSlotData h marks children ret //
    (∀ i j, i ≠ j → ∀ v, levelColoredSlotJoinedLabels (data i) v → ¬ levelColoredSlotJoinedLabels (data j) v) ∧
    LevelOrderedSlotSeedCoverage (fun i => levelColoredSlotJoinedLabels (data i)) marks children}

def levelOrderedColoredSlotBlock (data : LevelOrderedColoredPointedSlots V h marks children ret c) (i : Fin c) :
    LevelPointedSlotBlock V h ret :=
  ⟨(data.val.val.1 i, data.val.val.2 i), {
    rootMember := data.val.property.rootMember i
    entryExcluded := data.val.property.entryExcluded i
    rootNonreturn := data.property.1 i
  }⟩

variable (colors : LevelSlotColorSpec h marks children ret)

include colors in
theorem level_ordered_colored_split_labels (data : LevelOrderedColoredPointedSlots V h marks children ret c) (i : Fin c) :
    levelColoredSlotJoinedLabels (levelPointedSlotSplit (marks := marks) (children := children)
      (levelOrderedColoredSlotBlock data i)) = data.val.val.1 i :=
  congrArg (fun block : LevelPointedSlotBlock V h ret => block.val.1)
    (level_colored_slot_join_split colors (levelOrderedColoredSlotBlock data i))

noncomputable def levelOrderedColoredSlotsSplit (data : LevelOrderedColoredPointedSlots V h marks children ret c) :
    LevelColoredSlotArray h marks children ret c := by
  refine ⟨(fun i => levelPointedSlotSplit (levelOrderedColoredSlotBlock data i)), ?_, ?_⟩
  · intro i j different v first second
    rw [level_ordered_colored_split_labels colors data i] at first
    rw [level_ordered_colored_split_labels colors data j] at second
    exact data.val.property.disjoint i j different v first second
  · intro v seed
    obtain ⟨i, member⟩ := data.property.2 v seed
    refine ⟨i, ?_⟩
    change levelColoredSlotJoinedLabels (levelPointedSlotSplit (levelOrderedColoredSlotBlock data i)) v
    rw [level_ordered_colored_split_labels colors data i]
    exact member

def levelOrderedColoredSlotsJoin (data : LevelColoredSlotArray h marks children ret c) :
    LevelOrderedColoredPointedSlots V h marks children ret c := by
  let raw : LevelOrderedPointedSlotData V h c :=
    ⟨((fun i => levelColoredSlotJoinedLabels (data.val i)), (fun i => (data.val i).root)), {
      rootMember := fun i => (levelColoredSlotJoin colors (data.val i)).property.rootMember
      entryExcluded := fun i => (levelColoredSlotJoin colors (data.val i)).property.entryExcluded
      disjoint := data.property.1
    }⟩
  exact ⟨raw, (fun i => level_colored_slot_root_nonreturn colors (data.val i)), data.property.2⟩

include colors in
theorem level_ordered_colored_slots_split_join (data : LevelColoredSlotArray h marks children ret c) :
    levelOrderedColoredSlotsSplit colors (levelOrderedColoredSlotsJoin colors data) = data := by
  apply Subtype.ext
  funext i
  exact level_pointed_slot_split_join colors (data.val i)

include colors in
theorem level_ordered_colored_slots_join_split (data : LevelOrderedColoredPointedSlots V h marks children ret c) :
    levelOrderedColoredSlotsJoin colors (levelOrderedColoredSlotsSplit colors data) = data := by
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · funext i
    exact level_ordered_colored_split_labels colors data i
  · rfl

include colors in
theorem level_colored_slot_array_return_unique (data : LevelColoredSlotArray h marks children ret c)
    (i j : Fin c) (first : (data.val i).absorbed = true) (second : (data.val j).absorbed = true) : i = j := by
  open Classical in
  apply Classical.byContradiction
  intro different
  have physical := (level_slot_absorbed_return_flag_iff (levelColoredSlotJoinedLabels (data.val i)) ret).mp
    ((level_colored_slot_join_return_flag colors (data.val i)).trans first)
  obtain ⟨r, returned, member⟩ := physical
  have other := (level_colored_slot_join_return colors (data.val j) r returned).mpr second
  exact data.property.1 i j different r member other

end ReducibleFlow.Formal

