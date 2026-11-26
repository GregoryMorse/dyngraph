module
public import LevelColoredSlotLabelStrata

@[expose] public section

/-! Every actual ordered source decoration has the exact colored slot
representation, with its original root and literal recursive return. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

local notation "Ordered" => LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected

theorem levelMarkedOrderedColorSpec (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    LevelSlotColorSpec h marks children ret where
  markNonroot := fun v marked => ordered.fst.val.snd.property.seedNonroot v (Or.inl marked)
  childNonroot := fun v child => ordered.fst.val.snd.property.seedNonroot v (Or.inr child)
  disjoint := disjoint
  properReturn := by
    intro r returned
    have proper := ordered.fst.val.snd.property.properReturn r returned
    exact ⟨Ne.symm proper.1, fun marked => proper.2 (Or.inl marked), fun child => proper.2 (Or.inr child)⟩

noncomputable def levelMarkedOrderedSlotRoot (ordered : Ordered) (i : Fin c) :
    LevelPartialRoot ordered.fst.val.fst :=
  let indexed := levelMarkedOrderedDecorationIndexed listing h (fun v => marks v ∨ children v) ret c selected ordered
  ⟨indexed.roots i, indexed.rootFixed i⟩

noncomputable def levelMarkedOrderedSlotBlock (ordered : Ordered) (i : Fin c) : LevelPointedSlotBlock V h ret := by
  let root := levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i
  refine ⟨((fun v => ordered.fst.val.fst.owner v = some root.val), root.val), ?_⟩
  refine ⟨root.property, ?_, ?_⟩
  · intro v member same
    change ordered.fst.val.fst.owner v = some root.val at member
    rw [same, ordered.fst.val.fst.entry] at member
    cases member
  · exact level_marked_root_not_return listing ordered.fst.val.fst ordered.fst.val.snd.val
      (fun v => marks v ∨ children v) ret ordered.fst.val.snd.property root

noncomputable def levelMarkedOrderedColoredSlot (ordered : Ordered) (i : Fin c) : LevelColoredSlotData h marks children ret :=
  levelPointedSlotSplit (levelMarkedOrderedSlotBlock listing h marks children ret c selected ordered i)

theorem level_marked_ordered_colored_slot_join (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) (i : Fin c) :
    levelColoredSlotJoin (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)
      (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i) =
    levelMarkedOrderedSlotBlock listing h marks children ret c selected ordered i :=
  level_colored_slot_join_split (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)
    (levelMarkedOrderedSlotBlock listing h marks children ret c selected ordered i)

theorem level_marked_ordered_colored_slot_root (ordered : Ordered) (i : Fin c) :
    (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i).root =
    (ordered.snd.val[i.val]'(by
      rw [level_marked_ordered_decoration_word_size listing h (fun v => marks v ∨ children v) ret c selected ordered]
      exact i.isLt)).val :=
  level_marked_ordered_decoration_indexed_root listing h (fun v => marks v ∨ children v) ret c selected ordered i

theorem level_marked_ordered_colored_slot_labels (ordered : Ordered) (i : Fin c) (v : V) :
    ((levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i).markLabels v ↔
      ordered.fst.val.fst.owner v = some (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i).val ∧ marks v) ∧
    ((levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i).childLabels v ↔
      ordered.fst.val.fst.owner v = some (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i).val ∧ children v) ∧
    ((levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i).fillerLabels v ↔
      ordered.fst.val.fst.owner v = some (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i).val ∧
        LevelOrdinaryFiller h marks children ret v) := ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

theorem level_marked_ordered_colored_slot_return (ordered : Ordered) (i : Fin c) :
    (levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i).absorbed =
    (levelPartialContentReturn ordered.fst.val.fst ret
      (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).isSome := by
  let root := levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i
  change levelSlotAbsorbedReturnFlag (fun v => ordered.fst.val.fst.owner v = some root.val) ret =
    (levelPartialContentReturn ordered.fst.val.fst ret root).isSome
  apply Bool.eq_iff_iff.mpr
  rw [level_slot_absorbed_return_flag_iff]
  have some_iff (option : Option (LevelPartialFiber ordered.fst.val.fst root)) :
      option.isSome = true ↔ ∃ a, option = some a := by
    cases option <;> simp
  rw [some_iff]
  constructor
  · rintro ⟨r, returned, member⟩
    exact ⟨⟨r, member⟩, (level_partial_content_return_some_iff ordered.fst.val.fst ret root ⟨r, member⟩).mpr returned⟩
  · rintro ⟨a, returned⟩
    exact ⟨a.val, (level_partial_content_return_some_iff ordered.fst.val.fst ret root a).mp returned, a.property⟩

end ReducibleFlow.Formal

