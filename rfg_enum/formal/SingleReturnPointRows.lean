module
public import LayerOutgoingRowAggregation
public import ContainedSubsets

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def SingleReturnNormal (normal : V → Prop) : Prop :=
  ∀ first second, ¬ normal first → ¬ normal second → first = second

noncomputable def singleReturnEligible (normal : V → Prop) : Bool := decide (∃ v, ¬ normal v)

noncomputable def singleReturnSubsetToRow (normal : V → Prop) (chosen : V → Prop) :
    LayerOutgoingRow {v : V // normal v} (singleReturnEligible normal) :=
  ⟨(subsetRestriction normal chosen, decide (∃ v, ¬ normal v ∧ chosen v)), by
    intro shot
    obtain ⟨v, outside, _⟩ := of_decide_eq_true shot
    exact decide_eq_true ⟨v, outside⟩⟩

def singleReturnRowToSubset (normal : V → Prop)
    (row : LayerOutgoingRow {v : V // normal v} (singleReturnEligible normal)) : V → Prop :=
  fun v => subsetExtension normal row.val.fst v ∨ (¬ normal v ∧ row.val.snd = true)

theorem single_return_subset_row_inverse (normal : V → Prop) (unique : SingleReturnNormal normal)
    (chosen : V → Prop) :
    singleReturnRowToSubset normal (singleReturnSubsetToRow normal chosen) = chosen := by
  funext v
  apply propext
  constructor
  · intro hit
    rcases hit with ⟨_, selected⟩ | ⟨outside, shot⟩
    · exact selected
    · obtain ⟨r, returnNode, selected⟩ := of_decide_eq_true shot
      have equal := unique v r outside returnNode
      exact equal.symm ▸ selected
  · intro selected
    by_cases ordinary : normal v
    · exact Or.inl ⟨ordinary, selected⟩
    · exact Or.inr ⟨ordinary, decide_eq_true ⟨v, ordinary, selected⟩⟩

theorem single_return_row_subset_inverse (normal : V → Prop)
    (row : LayerOutgoingRow {v : V // normal v} (singleReturnEligible normal)) :
    singleReturnSubsetToRow normal (singleReturnRowToSubset normal row) = row := by
  apply Subtype.ext
  apply Prod.ext
  · funext v
    apply propext
    constructor
    · intro hit
      rcases hit with ⟨_, selected⟩ | ⟨outside, _⟩
      · exact selected
      · exact False.elim (outside v.property)
    · intro selected
      exact Or.inl ⟨v.property, selected⟩
  · apply Bool.eq_iff_iff.mpr
    change decide (∃ v, ¬ normal v ∧ singleReturnRowToSubset normal row v) = true ↔ row.val.snd = true
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨v, outside, hit⟩
      rcases hit with ⟨ordinary, _⟩ | ⟨_, shot⟩
      · exact False.elim (outside ordinary)
      · exact shot
    · intro shot
      obtain ⟨v, outside⟩ := of_decide_eq_true (row.property shot)
      exact ⟨v, outside, Or.inr ⟨outside, shot⟩⟩

noncomputable def singleReturnSubsetRowLabels (normal : V → Prop) (unique : SingleReturnNormal normal) :
    LabelIso (V → Prop) (LayerOutgoingRow {v : V // normal v} (singleReturnEligible normal)) where
  forward := singleReturnSubsetToRow normal
  backward := singleReturnRowToSubset normal
  left_inverse := single_return_subset_row_inverse normal unique
  right_inverse := single_return_row_subset_inverse normal

theorem single_return_nonreturn_exists (normal : V → Prop) (chosen : V → Prop) :
    (∃ v : {v : V // normal v}, (singleReturnSubsetToRow normal chosen).val.fst v) ↔
      ∃ v, normal v ∧ chosen v :=
  ⟨fun ⟨v, selected⟩ => ⟨v.val, v.property, selected⟩,
    fun ⟨v, ordinary, selected⟩ => ⟨⟨v, ordinary⟩, selected⟩⟩

theorem single_return_source_tag (normal : V → Prop) (oldClass : Bool) (chosen : V → Prop) :
    layerOutgoingRowTag oldClass (singleReturnSubsetToRow normal chosen) =
      (oldClass || decide (∃ v, normal v ∧ chosen v), decide (∃ v, ¬ normal v ∧ chosen v)) := by
  apply Prod.ext
  · change (oldClass || decide (∃ v : {v : V // normal v}, chosen v.val)) =
      (oldClass || decide (∃ v, normal v ∧ chosen v))
    have same : (∃ v : {v : V // normal v}, chosen v.val) ↔ ∃ v, normal v ∧ chosen v :=
      single_return_nonreturn_exists normal chosen
    rw [propext same]
  · rfl

theorem single_return_source_weighted_sum (vertices : FiniteListing V) (normal : V → Prop)
    (unique : SingleReturnNormal normal)
    (weight : LayerOutgoingRow {v : V // normal v} (singleReturnEligible normal) → Int) :
    ((predicateListing vertices.elements vertices.complete).elements.map
      (fun chosen => weight (singleReturnSubsetToRow normal chosen))).sum =
      ((layerOutgoingRowListing (subtypeListing vertices normal) (singleReturnEligible normal)).elements.map weight).sum :=
  weighted_sum_relabel_integer _ _ (singleReturnSubsetRowLabels normal unique) _ weight (fun _ => rfl)

noncomputable def singleReturnSourceTag (normal : V → Prop) (oldClass : Bool) (chosen : V → Prop) : Bool × Bool :=
  (oldClass || decide (∃ v, normal v ∧ chosen v), decide (∃ v, ¬ normal v ∧ chosen v))

theorem single_return_source_tag_count (vertices : FiniteListing V) (normal : V → Prop)
    (unique : SingleReturnNormal normal) (oldClass : Bool) (cell : Bool × Bool) :
    finiteCardinality ⟨tagFiberListing (predicateListing vertices.elements vertices.complete)
      (singleReturnSourceTag normal oldClass) cell⟩ =
      layerOutgoingCellCoefficient (subtypeListing vertices normal) oldClass (singleReturnEligible normal) cell := by
  let labels := markedSubtypeLabels (singleReturnSubsetRowLabels normal unique)
    (fun chosen => singleReturnSourceTag normal oldClass chosen = cell)
    (fun row => layerOutgoingRowTag oldClass row = cell)
    (fun chosen => by
      change layerOutgoingRowTag oldClass (singleReturnSubsetToRow normal chosen) = cell ↔ _
      rw [single_return_source_tag]
      rfl)
  have count := cardinality_bijection
    ⟨tagFiberListing (predicateListing vertices.elements vertices.complete) (singleReturnSourceTag normal oldClass) cell⟩
    ⟨tagFiberListing (layerOutgoingRowListing (subtypeListing vertices normal) (singleReturnEligible normal))
      (layerOutgoingRowTag oldClass) cell⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.trans (layer_outgoing_row_tag_count (subtypeListing vertices normal)
    oldClass (singleReturnEligible normal) cell)

theorem single_return_row_nonreturn_degree (vertices : FiniteListing V) (normal : V → Prop)
    (chosen : V → Prop) :
    selectionSize (subtypeListing vertices normal).elements
      (singleReturnSubsetToRow normal chosen).val.fst =
      selectionSize vertices.elements (fun v => normal v ∧ chosen v) := by
  have contained : ∀ v, normal v ∧ chosen v → normal v := fun _ hit => hit.1
  have count := contained_selection_size vertices contained
  have flags : subsetRestriction normal (fun v => normal v ∧ chosen v) = subsetRestriction normal chosen := by
    funext v
    apply propext
    exact ⟨fun hit => hit.2, fun hit => ⟨v.property, hit⟩⟩
  rw [flags] at count
  exact count


end ReducibleFlow.Formal

