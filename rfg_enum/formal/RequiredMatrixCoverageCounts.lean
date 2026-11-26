module
public import MatrixRowIsolation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w q
variable {A : Type u} {B : Type w} {C : Type q}

def reverseSumLabels (B : Type w) (C : Type q) : LabelIso (Sum B C) (Sum C B) where
  forward := fun side => match side with | .inl b => .inr b | .inr c => .inl c
  backward := fun side => match side with | .inl c => .inr c | .inr b => .inl b
  left_inverse := by intro side; cases side <;> rfl
  right_inverse := by intro side; cases side <;> rfl

noncomputable def freeMandatoryTargetLabels (required : B → Prop) :
    LabelIso B (Sum {b // ¬ required b} {b // required b}) :=
  (predicateLabelIso required).trans (reverseSumLabels _ _)

theorem free_mandatory_target_marks (required : B → Prop) (b : B) :
    MandatoryTarget ((freeMandatoryTargetLabels required).forward b) ↔ required b := by
  dsimp only [freeMandatoryTargetLabels, LabelIso.trans, reverseSumLabels, predicateLabelIso]
  unfold predicateSplit
  by_cases needed : required b
  · rw [dif_pos needed]
    exact ⟨fun _ => needed, fun _ => True.intro⟩
  · rw [dif_neg needed]
    exact ⟨False.elim, fun hit => needed hit⟩

def nonemptyMatrixTargetTransport (labels : LabelIso B C) (required : B → Prop) (nextRequired : C → Prop)
    (marks : ∀ b, nextRequired (labels.forward b) ↔ required b)
    (edges : NonemptyRequiredMatrix A B required) : NonemptyRequiredMatrix A C nextRequired :=
  ⟨fun a c => edges.val a (labels.backward c), by
    intro a
    obtain ⟨b, edge⟩ := edges.property.1 a
    refine ⟨labels.forward b, ?_⟩
    change edges.val a (labels.backward (labels.forward b))
    rw [labels.left_inverse]
    exact edge, by
    intro c needed
    have old : required (labels.backward c) :=
      (marks (labels.backward c)).mp ((labels.right_inverse c).symm ▸ needed)
    exact edges.property.2 (labels.backward c) old⟩

theorem nonempty_matrix_target_transport_roundtrip (labels : LabelIso B C)
    (required : B → Prop) (nextRequired : C → Prop)
    (marks : ∀ b, nextRequired (labels.forward b) ↔ required b)
    (edges : NonemptyRequiredMatrix A B required) :
    nonemptyMatrixTargetTransport labels.symm nextRequired required
      (fun c => by
        change required (labels.backward c) ↔ nextRequired c
        have point := (marks (labels.backward c)).symm
        rw [labels.right_inverse] at point
        exact point)
      (nonemptyMatrixTargetTransport labels required nextRequired marks edges) = edges := by
  apply Subtype.ext
  funext a b
  change edges.val a (labels.backward (labels.forward b)) = edges.val a b
  rw [labels.left_inverse]

def nonemptyMatrixTargetLabels (labels : LabelIso B C) (required : B → Prop) (nextRequired : C → Prop)
    (marks : ∀ b, nextRequired (labels.forward b) ↔ required b) :
    LabelIso (NonemptyRequiredMatrix A B required) (NonemptyRequiredMatrix A C nextRequired) where
  forward := nonemptyMatrixTargetTransport labels required nextRequired marks
  backward := nonemptyMatrixTargetTransport labels.symm nextRequired required
    (fun c => by
      change required (labels.backward c) ↔ nextRequired c
      have point := (marks (labels.backward c)).symm
      rw [labels.right_inverse] at point
      exact point)
  left_inverse := nonempty_matrix_target_transport_roundtrip labels required nextRequired marks
  right_inverse := by
    intro edges
    apply Subtype.ext
    funext a c
    change edges.val a (labels.forward (labels.backward c)) = edges.val a c
    rw [labels.right_inverse]

theorem nonempty_required_matrix_target_count (rows : FiniteListing A) (source : FiniteListing B)
    (target : FiniteListing C) (labels : LabelIso B C) (required : B → Prop) (nextRequired : C → Prop)
    (marks : ∀ b, nextRequired (labels.forward b) ↔ required b) :
    finiteCardinality ⟨nonemptyRequiredMatrixListing rows source required⟩ =
      finiteCardinality ⟨nonemptyRequiredMatrixListing rows target nextRequired⟩ := by
  let iso := nonemptyMatrixTargetLabels (A := A) labels required nextRequired marks
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

def nonemptyMandatoryToFullRows (rows : FiniteListing A)
    (edges : NonemptyRequiredMatrix A (Sum B C) MandatoryTarget) :
    {edges : RequiredColumns A (Sum B C) MandatoryTarget // AllHit rows.elements (RowHit edges)} :=
  ⟨⟨edges.val, edges.property.2⟩, fun a _ => edges.property.1 a⟩

def fullRowsToNonemptyMandatory (rows : FiniteListing A)
    (edges : {edges : RequiredColumns A (Sum B C) MandatoryTarget // AllHit rows.elements (RowHit edges)}) :
    NonemptyRequiredMatrix A (Sum B C) MandatoryTarget :=
  ⟨edges.val.val, (fun a => edges.property a (rows.complete a)), edges.val.property⟩

theorem nonempty_mandatory_matrix_count (rows : FiniteListing A) (free : FiniteListing B)
    (mandatory : FiniteListing C) :
    finiteCardinality ⟨nonemptyRequiredMatrixListing rows (sumListing free mandatory) MandatoryTarget⟩ =
      BipartiteCoverageNumber rows free mandatory :=
  cardinality_bijection _ _ (nonemptyMandatoryToFullRows rows) (fullRowsToNonemptyMandatory rows)
    (fun _ => rfl) (fun _ => rfl)

theorem nonempty_required_matrix_coverage_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) :
    finiteCardinality ⟨nonemptyRequiredMatrixListing rows targets required⟩ =
      BipartiteCoverageNumber rows (subtypeListing targets (fun b => ¬ required b))
        (subtypeListing targets required) := by
  rw [nonempty_required_matrix_target_count rows targets
    (sumListing (subtypeListing targets (fun b => ¬ required b)) (subtypeListing targets required))
    (freeMandatoryTargetLabels required) required MandatoryTarget (free_mandatory_target_marks required),
    nonempty_mandatory_matrix_count]

theorem nonempty_required_matrix_shooting_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) :
    finiteCardinality ⟨nonemptyRequiredMatrixListing rows targets required⟩ =
      CoverageLiftNumber rows.elements.length (targets.elements.length - selectionSize targets.elements required)
        (selectionSize targets.elements required) := by
  have sizes := subset_and_complement_size targets required
  rw [selection_size_listing] at sizes
  have freeSize : (subtypeListing targets (fun b => ¬ required b)).elements.length =
      targets.elements.length - selectionSize targets.elements required := by omega
  have actual := bipartite_coverage_target_sieve rows
    (subtypeListing targets (fun b => ¬ required b)) (subtypeListing targets required)
  rw [freeSize, selection_size_listing] at actual
  have numeric := onto_mandatory_free_targets_formula rows.elements.length (selectionSize targets.elements required)
    (targets.elements.length - selectionSize targets.elements required)
  rw [nonempty_required_matrix_coverage_count rows targets required]
  omega

theorem fixed_isolated_matrix_shooting_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (isolated : A → Prop) :
    finiteCardinality ⟨fixedIsolatedMatrixListing rows targets required isolated⟩ =
      CoverageLiftNumber (rows.elements.length - selectionSize rows.elements isolated)
        (targets.elements.length - selectionSize targets.elements required) (selectionSize targets.elements required) := by
  have sizes := subset_and_complement_size rows isolated
  rw [selection_size_listing] at sizes
  have remaining : (subtypeListing rows (fun a => ¬ isolated a)).elements.length =
      rows.elements.length - selectionSize rows.elements isolated := by omega
  rw [fixed_isolated_matrix_count rows targets required isolated,
    nonempty_required_matrix_shooting_count (subtypeListing rows (fun a => ¬ isolated a)) targets required, remaining]

end ReducibleFlow.Formal

