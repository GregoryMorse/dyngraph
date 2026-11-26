module
public import SingleReturnPointRows

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

abbrev LayerOutgoingDegreeCell (targets : FiniteListing V) (added : Nat) (eligible shot : Bool) :=
  {choice : (V → Prop) × Bool //
    selectionSize targets.elements choice.fst = added ∧ choice.snd = shot ∧
      (choice.snd = true → eligible = true)}

noncomputable def layerOutgoingDegreeCellListing (targets : FiniteListing V)
    (added : Nat) (eligible shot : Bool) :
    FiniteListing (LayerOutgoingDegreeCell targets added eligible shot) :=
  subtypeListing (productListing (predicateListing targets.elements targets.complete) boolListing) _

def layerOutgoingDegreeCellLabels (targets : FiniteListing V) (added : Nat) (eligible shot : Bool)
    (permitted : shot = true → eligible = true) :
    LabelIso {chosen : V → Prop // selectionSize targets.elements chosen = added}
      (LayerOutgoingDegreeCell targets added eligible shot) where
  forward := fun chosen => ⟨(chosen.val, shot), chosen.property, rfl, permitted⟩
  backward := fun choice => ⟨choice.val.fst, choice.property.1⟩
  left_inverse := fun _ => rfl
  right_inverse := by
    intro choice
    apply Subtype.ext
    exact Prod.ext rfl choice.property.2.1.symm

theorem layer_outgoing_degree_cell_count (targets : FiniteListing V) (added : Nat) (eligible shot : Bool) :
    finiteCardinality ⟨layerOutgoingDegreeCellListing targets added eligible shot⟩ =
      if shot = true → eligible = true then Binomial targets.elements.length added else 0 := by
  by_cases permitted : shot = true → eligible = true
  · rw [if_pos permitted]
    let labels := layerOutgoingDegreeCellLabels targets added eligible shot permitted
    rw [cardinality_bijection _ ⟨subsetSizeListing targets added⟩
      labels.backward labels.forward labels.right_inverse labels.left_inverse]
    exact finite_subset_size_count targets added
  · rw [if_neg permitted]
    apply cardinality_empty
    intro choice
    exact permitted (fun shooting => choice.property.2.2 (choice.property.2.1.trans shooting))

noncomputable def layerOutgoingDegreeRowTag (targets : FiniteListing V) {eligible : Bool}
    (row : LayerOutgoingRow V eligible) : Fin (targets.elements.length + 1) × Bool :=
  (⟨selectionSize targets.elements row.val.fst,
    Nat.lt_succ_of_le (selection_size_bound _ _)⟩, row.val.snd)

noncomputable def layerOutgoingDegreeTagLabels (targets : FiniteListing V) (eligible : Bool)
    (cell : Fin (targets.elements.length + 1) × Bool) :
    LabelIso (TagFiber (layerOutgoingDegreeRowTag targets (eligible := eligible)) cell)
      (LayerOutgoingDegreeCell targets cell.fst.val eligible cell.snd) where
  forward := fun choice => ⟨choice.val.val,
    congrArg (fun tag => tag.fst.val) choice.property,
    congrArg Prod.snd choice.property, choice.val.property⟩
  backward := fun choice => ⟨⟨choice.val, choice.property.2.2⟩,
    Prod.ext (Fin.ext choice.property.1) choice.property.2.1⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def layerOutgoingDegreeCoefficient (targets : FiniteListing V) (eligible : Bool)
    (cell : Fin (targets.elements.length + 1) × Bool) : Nat :=
  if cell.snd = true → eligible = true then Binomial targets.elements.length cell.fst.val else 0

theorem layer_outgoing_degree_row_tag_count (targets : FiniteListing V) (eligible : Bool)
    (cell : Fin (targets.elements.length + 1) × Bool) :
    finiteCardinality ⟨tagFiberListing (layerOutgoingRowListing targets eligible)
      (layerOutgoingDegreeRowTag targets) cell⟩ = layerOutgoingDegreeCoefficient targets eligible cell := by
  let labels := layerOutgoingDegreeTagLabels targets eligible cell
  rw [cardinality_bijection _ ⟨layerOutgoingDegreeCellListing targets cell.fst.val eligible cell.snd⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  exact layer_outgoing_degree_cell_count targets cell.fst.val eligible cell.snd

noncomputable def singleReturnSourceDegreeTag (vertices : FiniteListing V) (normal : V → Prop)
    (chosen : V → Prop) : Fin ((subtypeListing vertices normal).elements.length + 1) × Bool :=
  layerOutgoingDegreeRowTag (subtypeListing vertices normal) (singleReturnSubsetToRow normal chosen)

/-- Refined per-source multiplicities are exact binomial subset counts
with the same actual optional-return eligibility guard as plain cells. -/
theorem single_return_source_degree_tag_count (vertices : FiniteListing V) (normal : V → Prop)
    (unique : SingleReturnNormal normal)
    (cell : Fin ((subtypeListing vertices normal).elements.length + 1) × Bool) :
    finiteCardinality ⟨tagFiberListing (predicateListing vertices.elements vertices.complete)
      (singleReturnSourceDegreeTag vertices normal) cell⟩ =
      layerOutgoingDegreeCoefficient (subtypeListing vertices normal) (singleReturnEligible normal) cell := by
  let labels := markedSubtypeLabels (singleReturnSubsetRowLabels normal unique)
    (fun chosen => singleReturnSourceDegreeTag vertices normal chosen = cell)
    (fun row => layerOutgoingDegreeRowTag (subtypeListing vertices normal) row = cell)
    (fun _ => Iff.rfl)
  have count := cardinality_bijection
    ⟨tagFiberListing (predicateListing vertices.elements vertices.complete) (singleReturnSourceDegreeTag vertices normal) cell⟩
    ⟨tagFiberListing (layerOutgoingRowListing (subtypeListing vertices normal) (singleReturnEligible normal))
      (layerOutgoingDegreeRowTag (subtypeListing vertices normal)) cell⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans (layer_outgoing_degree_row_tag_count (subtypeListing vertices normal)
    (singleReturnEligible normal) cell)

end ReducibleFlow.Formal


