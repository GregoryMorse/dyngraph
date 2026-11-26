module
public import LevelOrderedColoredSlotArrays

@[expose] public section

/-! Complete colored allocations of every actual ordered source
decoration, including derived mandatory seed coverage and return flags. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

variable (listing : FiniteListing V) (h : V) (marks children : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h (fun v => marks v ∨ children v) ret → Prop)

local notation "Ordered" => LevelMarkedOrderedConeDecorations listing h (fun v => marks v ∨ children v) ret c selected

noncomputable def levelMarkedOrderedColoredPointedSlots (ordered : Ordered) :
    LevelOrderedColoredPointedSlots V h marks children ret c := by
  let indexed := levelMarkedOrderedDecorationIndexed listing h (fun v => marks v ∨ children v) ret c selected ordered
  let slots := levelMarkedOrderedDecorationSlots listing h (fun v => marks v ∨ children v) ret c selected ordered
  refine ⟨slots, ?_, ?_⟩
  · intro i
    exact (levelMarkedOrderedSlotBlock listing h marks children ret c selected ordered i).property.rootNonreturn
  · intro v seed
    have assigned := ordered.fst.val.snd.property.covered v seed
    obtain ⟨root, owned⟩ := level_partial_owner_root_exists ordered.fst.val.fst v assigned
    obtain ⟨i, same⟩ := indexed.complete root.val root.property
    refine ⟨i, ?_⟩
    change ordered.fst.val.fst.owner v = some (indexed.roots i)
    rw [same]
    exact owned

noncomputable def levelMarkedOrderedColorAllocation (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    LevelColoredSlotArray h marks children ret c :=
  levelOrderedColoredSlotsSplit (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)
    (levelMarkedOrderedColoredPointedSlots listing h marks children ret c selected ordered)

theorem level_marked_ordered_color_allocation_slot (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) (i : Fin c) :
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i =
      levelMarkedOrderedColoredSlot listing h marks children ret c selected ordered i := rfl

theorem level_marked_ordered_color_allocation_join (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) :
    levelOrderedColoredSlotsJoin (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)
      (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered) =
    levelMarkedOrderedColoredPointedSlots listing h marks children ret c selected ordered :=
  level_ordered_colored_slots_join_split (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)
    (levelMarkedOrderedColoredPointedSlots listing h marks children ret c selected ordered)

theorem level_marked_ordered_color_allocation_covered (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered)
    (v : V) (seed : marks v ∨ children v) :
    ∃ i, levelColoredSlotJoinedLabels
      ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i) v :=
  (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).property.2 v seed

theorem level_marked_ordered_color_allocation_return (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered) (i : Fin c) :
    ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i).absorbed =
    (levelPartialContentReturn ordered.fst.val.fst ret
      (levelMarkedOrderedSlotRoot listing h marks children ret c selected ordered i)).isSome := by
  rw [level_marked_ordered_color_allocation_slot]
  exact level_marked_ordered_colored_slot_return listing h marks children ret c selected ordered i

theorem level_marked_ordered_color_allocation_return_unique (disjoint : ∀ v, marks v → ¬ children v) (ordered : Ordered)
    (i j : Fin c)
    (first : ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val i).absorbed = true)
    (second : ((levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered).val j).absorbed = true) : i = j :=
  level_colored_slot_array_return_unique (levelMarkedOrderedColorSpec listing h marks children ret c selected disjoint ordered)
    (levelMarkedOrderedColorAllocation listing h marks children ret c selected disjoint ordered) i j first second

end ReducibleFlow.Formal

