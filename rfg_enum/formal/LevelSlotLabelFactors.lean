module
public import LevelMarkedGraphLabelStrata

@[expose] public section

/-! One ordered slot's actual contained label selections and designated
root choices. Their cardinalities are the printed three-binomial factors. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev LevelSlotLabelSelections (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) :=
  ContainedSubset listing markPool m × ContainedSubset listing childPool x × ContainedSubset listing fillerPool z

noncomputable def levelSlotLabelSelectionsListing (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) : FiniteListing (LevelSlotLabelSelections listing markPool childPool fillerPool m x z) :=
  productListing (containedSubsetListing listing markPool m)
    (productListing (containedSubsetListing listing childPool x) (containedSubsetListing listing fillerPool z))

theorem level_slot_label_selections_count (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) :
    finiteCardinality ⟨levelSlotLabelSelectionsListing listing markPool childPool fillerPool m x z⟩ =
    Binomial (selectionSize listing.elements markPool) m *
      Binomial (selectionSize listing.elements childPool) x * Binomial (selectionSize listing.elements fillerPool) z := by
  rw [cardinality_product ⟨containedSubsetListing listing markPool m⟩
    ⟨productListing (containedSubsetListing listing childPool x) (containedSubsetListing listing fillerPool z)⟩,
    cardinality_product ⟨containedSubsetListing listing childPool x⟩ ⟨containedSubsetListing listing fillerPool z⟩]
  rw [contained_subset_count, contained_subset_count, contained_subset_count, Nat.mul_assoc]

abbrev LevelSlotPointedLabels (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (rootColor : LevelSlotLabelSelections listing markPool childPool fillerPool m x z → V → Prop) :=
  Sigma (fun selection => {v : V // rootColor selection v})

noncomputable def levelSlotPointedLabelsListing (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (rootColor : LevelSlotLabelSelections listing markPool childPool fillerPool m x z → V → Prop) :
    FiniteListing (LevelSlotPointedLabels listing markPool childPool fillerPool m x z rootColor) :=
  sigmaListing (levelSlotLabelSelectionsListing listing markPool childPool fillerPool m x z)
    (fun selection => subtypeListing listing (rootColor selection))

theorem level_slot_pointed_labels_count (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) (rootColor : LevelSlotLabelSelections listing markPool childPool fillerPool m x z → V → Prop)
    (rootCount : Nat) (counts : ∀ selection, selectionSize listing.elements (rootColor selection) = rootCount) :
    finiteCardinality ⟨levelSlotPointedLabelsListing listing markPool childPool fillerPool m x z rootColor⟩ =
    Binomial (selectionSize listing.elements markPool) m *
      Binomial (selectionSize listing.elements childPool) x * Binomial (selectionSize listing.elements fillerPool) z * rootCount := by
  rw [cardinality_sigma (levelSlotLabelSelectionsListing listing markPool childPool fillerPool m x z)
    (fun selection => ⟨subtypeListing listing (rootColor selection)⟩)]
  have fibers (selection : LevelSlotLabelSelections listing markPool childPool fillerPool m x z) :
      finiteCardinality ⟨subtypeListing listing (rootColor selection)⟩ = rootCount := by
    rw [cardinality_from_listing _ (subtypeListing listing (rootColor selection)), selection_size_listing, counts]
  simp only [fibers]
  rw [sum_map_constant, ← cardinality_from_listing
    ⟨levelSlotLabelSelectionsListing listing markPool childPool fillerPool m x z⟩
    (levelSlotLabelSelectionsListing listing markPool childPool fillerPool m x z),
    level_slot_label_selections_count]

theorem level_slot_mark_root_label_factor (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) :
    finiteCardinality ⟨levelSlotPointedLabelsListing listing markPool childPool fillerPool m x z (fun selection => selection.1.val)⟩ =
    Binomial (selectionSize listing.elements markPool) m *
      Binomial (selectionSize listing.elements childPool) x * Binomial (selectionSize listing.elements fillerPool) z * m :=
  level_slot_pointed_labels_count listing markPool childPool fillerPool m x z _ m (fun selection => selection.1.property.2)

theorem level_slot_child_root_label_factor (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) :
    finiteCardinality ⟨levelSlotPointedLabelsListing listing markPool childPool fillerPool m x z (fun selection => selection.2.1.val)⟩ =
    Binomial (selectionSize listing.elements markPool) m *
      Binomial (selectionSize listing.elements childPool) x * Binomial (selectionSize listing.elements fillerPool) z * x :=
  level_slot_pointed_labels_count listing markPool childPool fillerPool m x z _ x (fun selection => selection.2.1.property.2)

theorem level_slot_filler_root_label_factor (listing : FiniteListing V) (markPool childPool fillerPool : V → Prop)
    (m x z : Nat) :
    finiteCardinality ⟨levelSlotPointedLabelsListing listing markPool childPool fillerPool m x z (fun selection => selection.2.2.val)⟩ =
    Binomial (selectionSize listing.elements markPool) m *
      Binomial (selectionSize listing.elements childPool) x * Binomial (selectionSize listing.elements fillerPool) z * z :=
  level_slot_pointed_labels_count listing markPool childPool fillerPool m x z _ z (fun selection => selection.2.2.property.2)

theorem level_slot_remaining_color_budget (listing : FiniteListing V) (pool : V → Prop) (size : Nat)
    (selected : ContainedSubset listing pool size) :
    selectionSize listing.elements (fun v => pool v ∧ ¬ selected.val v) =
      selectionSize listing.elements pool - size := by
  have split := selection_size_test_partition listing.elements pool selected.val
  have remainder : (fun v => ¬ selected.val v ∧ pool v) = (fun v => pool v ∧ ¬ selected.val v) := by
    funext v
    exact propext And.comm
  have chosen : (fun v => selected.val v ∧ pool v) = selected.val := by
    funext v
    exact propext ⟨And.left, fun hit => ⟨hit, selected.property.1 v hit⟩⟩
  rw [remainder, chosen, selected.property.2] at split
  omega

end ReducibleFlow.Formal

