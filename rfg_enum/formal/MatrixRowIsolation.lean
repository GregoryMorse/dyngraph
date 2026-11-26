module
public import CoverageLift
public import FiniteMarkedSelection

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

def matrixIsolatedRows {required : B → Prop} (edges : RequiredColumns A B required) : A → Prop :=
  fun a => ∀ b, ¬ edges.val a b

abbrev FixedIsolatedMatrix (A : Type u) (B : Type w) (required : B → Prop) (isolated : A → Prop) :=
  {edges : RequiredColumns A B required // ∀ a, matrixIsolatedRows edges a ↔ isolated a}

abbrev NonemptyRequiredMatrix (A : Type u) (B : Type w) (required : B → Prop) :=
  {edges : A → B → Prop // (∀ a, ∃ b, edges a b) ∧ (∀ b, required b → ∃ a, edges a b)}

noncomputable def fixedIsolatedMatrixListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (isolated : A → Prop) : FiniteListing (FixedIsolatedMatrix A B required isolated) :=
  subtypeListing (requiredColumnsListing rows targets required) _

noncomputable def nonemptyRequiredMatrixListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) : FiniteListing (NonemptyRequiredMatrix A B required) :=
  subtypeListing (matrixListing rows targets) _

noncomputable def restrictIsolatedMatrix {required : B → Prop} {isolated : A → Prop}
    (edges : FixedIsolatedMatrix A B required isolated) :
    NonemptyRequiredMatrix {a : A // ¬ isolated a} B required :=
  ⟨fun a b => edges.val.val a.val b, by
    intro a
    apply Classical.byContradiction
    intro noOut
    exact a.property ((edges.property a.val).mp (fun b edge => noOut ⟨b, edge⟩)), by
    intro b needed
    obtain ⟨a, edge⟩ := edges.val.property b needed
    exact ⟨⟨a, fun isolatedA => (edges.property a).mpr isolatedA b edge⟩, edge⟩⟩

def extendIsolatedMatrix {required : B → Prop} {isolated : A → Prop}
    (edges : NonemptyRequiredMatrix {a : A // ¬ isolated a} B required) :
    FixedIsolatedMatrix A B required isolated :=
  ⟨⟨fun a b => ∃ allowed : ¬ isolated a, edges.val ⟨a, allowed⟩ b, by
    intro b needed
    obtain ⟨a, edge⟩ := edges.property.2 b needed
    exact ⟨a.val, a.property, edge⟩⟩, by
      intro a
      constructor
      · intro noOut
        apply Classical.byContradiction
        intro allowed
        obtain ⟨b, edge⟩ := edges.property.1 ⟨a, allowed⟩
        exact noOut b ⟨allowed, edge⟩
      · intro isolatedA b ⟨allowed, _⟩
        exact allowed isolatedA⟩

theorem extend_restrict_isolated_matrix {required : B → Prop} {isolated : A → Prop}
    (edges : FixedIsolatedMatrix A B required isolated) :
    extendIsolatedMatrix (restrictIsolatedMatrix edges) = edges := by
  apply Subtype.ext
  apply Subtype.ext
  funext a b
  apply propext
  exact ⟨fun ⟨_, edge⟩ => edge, fun edge =>
    ⟨fun isolatedA => (edges.property a).mpr isolatedA b edge, edge⟩⟩

theorem restrict_extend_isolated_matrix {required : B → Prop} {isolated : A → Prop}
    (edges : NonemptyRequiredMatrix {a : A // ¬ isolated a} B required) :
    restrictIsolatedMatrix (extendIsolatedMatrix edges) = edges := by
  apply Subtype.ext
  funext a b
  apply propext
  exact ⟨fun ⟨_, edge⟩ => edge, fun edge => ⟨a.property, edge⟩⟩

noncomputable def isolatedMatrixRestrictionLabels (required : B → Prop) (isolated : A → Prop) :
    LabelIso (FixedIsolatedMatrix A B required isolated)
      (NonemptyRequiredMatrix {a : A // ¬ isolated a} B required) where
  forward := restrictIsolatedMatrix
  backward := extendIsolatedMatrix
  left_inverse := extend_restrict_isolated_matrix
  right_inverse := restrict_extend_isolated_matrix

theorem fixed_isolated_matrix_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : B → Prop) (isolated : A → Prop) :
    finiteCardinality ⟨fixedIsolatedMatrixListing rows targets required isolated⟩ =
      finiteCardinality ⟨nonemptyRequiredMatrixListing (subtypeListing rows (fun a => ¬ isolated a)) targets required⟩ :=
  cardinality_bijection _ _ restrictIsolatedMatrix extendIsolatedMatrix
    extend_restrict_isolated_matrix restrict_extend_isolated_matrix

end ReducibleFlow.Formal

