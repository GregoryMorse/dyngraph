module
public import TaggedPredicateCounting
public import ColorPopulationVectors

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def LayerOutgoingSubsetSpec (oldClass newClass : Bool) (selected : V → Prop) : Prop :=
  newClass = (oldClass || decide (∃ v, selected v))

abbrev LayerOutgoingSubset (V : Type u) (oldClass newClass : Bool) :=
  {selected : V → Prop // LayerOutgoingSubsetSpec oldClass newClass selected}

noncomputable def layerOutgoingSubsetListing (targets : FiniteListing V) (oldClass newClass : Bool) :
    FiniteListing (LayerOutgoingSubset V oldClass newClass) :=
  subtypeListing (predicateListing targets.elements targets.complete) (LayerOutgoingSubsetSpec oldClass newClass)

theorem layer_outgoing_empty_unique (selected : LayerOutgoingSubset V false false) :
    selected.val = fun _ => False := by
  have empty : ¬ ∃ v, selected.val v := by
    have equation := selected.property.symm
    change decide (∃ v, selected.val v) = false at equation
    exact of_decide_eq_false equation
  funext v
  apply propext
  exact ⟨fun edge => False.elim (empty ⟨v, edge⟩), False.elim⟩

def layerOutgoingNonemptyLabels :
    LabelIso (LayerOutgoingSubset V false true) {selected : V → Prop // ∃ v, selected v} where
  forward := fun selected => ⟨selected.val, by
    have equation := selected.property.symm
    change decide (∃ v, selected.val v) = true at equation
    exact of_decide_eq_true equation⟩
  backward := fun selected => ⟨selected.val, by
    change true = decide (∃ v, selected.val v)
    exact (decide_eq_true selected.property).symm⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

def layerOutgoingAllLabels : LabelIso (LayerOutgoingSubset V true true) (V → Prop) where
  forward := Subtype.val
  backward := fun selected => ⟨selected, by simp [LayerOutgoingSubsetSpec]⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

/-- A zero-degree class remains zero in exactly one way; its positive
update has 2^t-1 choices. An already-positive class has 2^t choices
and cannot become zero. The target set excludes the return. -/
theorem layer_outgoing_subset_count (targets : FiniteListing V) (oldClass newClass : Bool) :
    finiteCardinality ⟨layerOutgoingSubsetListing targets oldClass newClass⟩ =
      if oldClass then (if newClass then 2 ^ targets.elements.length else 0)
      else (if newClass then 2 ^ targets.elements.length - 1 else 1) := by
  cases oldClass with
  | false =>
    cases newClass with
    | false =>
      let empty : LayerOutgoingSubset V false false :=
        ⟨fun _ => False, by simp [LayerOutgoingSubsetSpec]⟩
      rw [cardinality_bijection _ ⟨unitListing⟩ (fun _ => ()) (fun _ => empty)
        (fun selected => Subtype.ext (layer_outgoing_empty_unique selected).symm)
        (fun value => by cases value; rfl)]
      exact cardinality_from_listing _ unitListing
    | true =>
      let labels := layerOutgoingNonemptyLabels (V := V)
      rw [cardinality_bijection _ ⟨nonemptyPredicateListing targets⟩ labels.forward labels.backward
        labels.left_inverse labels.right_inverse]
      exact nonempty_predicate_count targets
  | true =>
    cases newClass with
    | false =>
      apply cardinality_empty
      intro selected
      have impossible := selected.property
      simp [LayerOutgoingSubsetSpec] at impossible
    | true =>
      let labels := layerOutgoingAllLabels (V := V)
      rw [cardinality_bijection _ ⟨predicateListing targets.elements targets.complete⟩
        labels.forward labels.backward labels.left_inverse labels.right_inverse]
      exact cardinality_predicates targets _

def LayerOutgoingCellSpec (oldClass newClass eligible shot : Bool) (choice : (V → Prop) × Bool) : Prop :=
  LayerOutgoingSubsetSpec oldClass newClass choice.fst ∧ choice.snd = shot ∧
    (choice.snd = true → eligible = true)

abbrev LayerOutgoingCell (V : Type u) (oldClass newClass eligible shot : Bool) :=
  {choice : (V → Prop) × Bool // LayerOutgoingCellSpec oldClass newClass eligible shot choice}

noncomputable def layerOutgoingCellListing (targets : FiniteListing V)
    (oldClass newClass eligible shot : Bool) :
    FiniteListing (LayerOutgoingCell V oldClass newClass eligible shot) :=
  subtypeListing (productListing (predicateListing targets.elements targets.complete) boolListing)
    (LayerOutgoingCellSpec oldClass newClass eligible shot)

def layerOutgoingCellLabels (oldClass newClass eligible shot : Bool)
    (permitted : shot = true → eligible = true) :
    LabelIso (LayerOutgoingSubset V oldClass newClass) (LayerOutgoingCell V oldClass newClass eligible shot) where
  forward := fun selected => ⟨(selected.val, shot), selected.property, rfl, permitted⟩
  backward := fun choice => ⟨choice.val.fst, choice.property.1⟩
  left_inverse := fun _ => rfl
  right_inverse := by
    intro choice
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact choice.property.2.1.symm

/-- The return bit is independent of non-return emission. When it is
not eligible, the shot-one cell is empty rather than an extra choice. -/
theorem layer_outgoing_cell_count (targets : FiniteListing V)
    (oldClass newClass eligible shot : Bool) :
    finiteCardinality ⟨layerOutgoingCellListing targets oldClass newClass eligible shot⟩ =
      if shot = true → eligible = true then
        (if oldClass then (if newClass then 2 ^ targets.elements.length else 0)
          else (if newClass then 2 ^ targets.elements.length - 1 else 1))
      else 0 := by
  by_cases permitted : shot = true → eligible = true
  · rw [if_pos permitted]
    let labels := layerOutgoingCellLabels (V := V) oldClass newClass eligible shot permitted
    rw [cardinality_bijection _ ⟨layerOutgoingSubsetListing targets oldClass newClass⟩
      labels.backward labels.forward labels.right_inverse labels.left_inverse]
    exact layer_outgoing_subset_count targets oldClass newClass
  · rw [if_neg permitted]
    apply cardinality_empty
    intro choice
    apply permitted
    intro shooting
    exact choice.property.2.2 (choice.property.2.1.trans shooting)

end ReducibleFlow.Formal

