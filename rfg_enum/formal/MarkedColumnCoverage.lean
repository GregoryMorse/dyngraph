module
public import MarkedDAGRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

theorem selection_size_positive_iff_exists (vertices : FiniteListing A) (selected : A → Prop) :
    0 < selectionSize vertices.elements selected ↔ ∃ a, selected a := by
  constructor
  · intro positive
    apply Classical.byContradiction
    intro absent
    have empty : vertices.elements.filter (fun a => decide (selected a)) = [] :=
      List.filter_eq_nil_iff.mpr (fun a _ => by
        have no : ¬ selected a := fun hit => absent ⟨a, hit⟩
        simp [no])
    have zero : selectionSize vertices.elements selected = 0 := by
      unfold selectionSize
      rw [empty]
      rfl
    omega
  · rintro ⟨a, hit⟩
    have nonzero : selectionSize vertices.elements selected ≠ 0 := by
      intro zero
      exact selection_size_zero_no_member zero (vertices.complete a) hit
    omega

abbrev NonemptyMarkedColumnStratum (rows : FiniteListing A) (B : Type w)
    (required : Option B → Prop) (d o : Nat) :=
  {edges : NonemptyRequiredMatrix A (Option B) required //
    selectionSize rows.elements (fun a => edges.val a none) = d ∧
      selectionSize rows.elements (fun a => ∀ b, ¬ edges.val a (some b)) = o}

abbrev FedMarkedShootingStratum (rows : FiniteListing A) (B : Type w)
    (required : Option B → Prop) (d o : Nat) :=
  {edges : MarkedShootingStratum rows B (fun b => required (some b)) d o //
    required none → ∃ a, edges.val.val a none}

def markedColumnsToFedShooting (rows : FiniteListing A) (required : Option B → Prop) (d o : Nat)
    (edges : NonemptyMarkedColumnStratum rows B required d o) : FedMarkedShootingStratum rows B required d o :=
  ⟨⟨⟨edges.val.val, edges.val.property.1, (fun b needed => edges.val.property.2 (some b) needed)⟩,
    edges.property⟩, fun needed => edges.val.property.2 none needed⟩

def fedShootingToMarkedColumns (rows : FiniteListing A) (required : Option B → Prop) (d o : Nat)
    (edges : FedMarkedShootingStratum rows B required d o) : NonemptyMarkedColumnStratum rows B required d o :=
  ⟨⟨edges.val.val.val, edges.val.val.property.1, by
    intro target needed
    cases target with
    | none => exact edges.property needed
    | some b => exact edges.val.val.property.2 b needed⟩, edges.val.property⟩

def markedColumnsFedShootingLabels (rows : FiniteListing A) (required : Option B → Prop) (d o : Nat) :
    LabelIso (NonemptyMarkedColumnStratum rows B required d o) (FedMarkedShootingStratum rows B required d o) where
  forward := markedColumnsToFedShooting rows required d o
  backward := fedShootingToMarkedColumns rows required d o
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def nonemptyMarkedColumnStratumListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (d o : Nat) : FiniteListing (NonemptyMarkedColumnStratum rows B required d o) :=
  subtypeListing (nonemptyRequiredMatrixListing rows (optionListing targets) required) _

noncomputable def fedMarkedShootingStratumListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (d o : Nat) : FiniteListing (FedMarkedShootingStratum rows B required d o) :=
  subtypeListing (markedShootingStratumListing rows targets (fun b => required (some b)) d o) _

theorem fed_marked_shooting_guard (rows : FiniteListing A) (required : Option B → Prop) (d o : Nat)
    (edges : MarkedShootingStratum rows B (fun b => required (some b)) d o) :
    (required none → ∃ a, edges.val.val a none) ↔ (required none → 0 < d) := by
  have hit : (∃ a, edges.val.val a none) ↔ 0 < d := by
    have selected := (selection_size_positive_iff_exists rows (markedMatrixHit edges.val)).symm
    rw [edges.property.1] at selected
    exact selected
  exact ⟨fun fed needed => hit.mp (fed needed), fun fed needed => hit.mpr (fed needed)⟩

theorem fed_marked_shooting_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (d o : Nat) :
    finiteCardinality ⟨fedMarkedShootingStratumListing rows targets required d o⟩ =
      if required none → 0 < d then finiteCardinality
        ⟨markedShootingStratumListing rows targets (fun b => required (some b)) d o⟩ else 0 := by
  by_cases feed : required none → 0 < d
  · rw [if_pos feed]
    apply cardinality_bijection _ _ (fun edges => edges.val)
      (fun edges => ⟨edges, (fed_marked_shooting_guard rows required d o edges).mpr feed⟩)
    · intro edges
      rfl
    · intro edges
      rfl
  · rw [if_neg feed]
    apply cardinality_empty
    intro edges
    exact feed ((fed_marked_shooting_guard rows required d o edges.val).mp edges.property)

theorem nonempty_marked_column_stratum_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (d o : Nat) :
    finiteCardinality ⟨nonemptyMarkedColumnStratumListing rows targets required d o⟩ =
      if required none → 0 < d then Binomial rows.elements.length d * Binomial d o *
        CoverageLiftNumber (rows.elements.length - o)
          (targets.elements.length - selectionSize targets.elements (fun b => required (some b)))
          (selectionSize targets.elements (fun b => required (some b))) else 0 := by
  rw [cardinality_bijection _ ⟨fedMarkedShootingStratumListing rows targets required d o⟩
    (markedColumnsToFedShooting rows required d o) (fedShootingToMarkedColumns rows required d o)
    (markedColumnsFedShootingLabels rows required d o).left_inverse
    (markedColumnsFedShootingLabels rows required d o).right_inverse,
    fed_marked_shooting_count rows targets required d o,
    marked_shooting_stratum_formula rows targets (fun b => required (some b)) d o]

theorem nonempty_marked_only_output (required : Option B → Prop)
    (edges : NonemptyRequiredMatrix A (Option B) required) (a : A) :
    (∀ b, ¬ edges.val a (some b)) ↔ edges.val a none ∧ ∀ target, edges.val a target → target = none := by
  constructor
  · intro only
    have hit : edges.val a none := by
      obtain ⟨target, edge⟩ := edges.property.1 a
      cases target with
      | none => exact edge
      | some b => exact False.elim (only b edge)
    refine ⟨hit, ?_⟩
    intro target edge
    cases target with
    | none => rfl
    | some b => exact False.elim (only b edge)
  · rintro ⟨_, only⟩ b edge
    have impossible := only (some b) edge
    cases impossible

end ReducibleFlow.Formal

