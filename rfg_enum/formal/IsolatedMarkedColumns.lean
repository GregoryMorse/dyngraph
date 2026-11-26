module
public import MarkedColumnCoverage

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

def ColumnOnlyMark (edges : A → Option B → Prop) (a : A) : Prop :=
  edges a none ∧ ∀ b, ¬ edges a (some b)

theorem restricted_isolated_mark_hits (rows : FiniteListing A) (required : Option B → Prop)
    (isolated : A → Prop) (edges : FixedIsolatedMatrix A (Option B) required isolated) :
    selectionSize (subtypeListing rows (fun a => ¬ isolated a)).elements
      (fun a => (restrictIsolatedMatrix edges).val a none) =
        selectionSize rows.elements (fun a => edges.val.val a none) := by
  have supported : ∀ a, edges.val.val a none → ¬ isolated a :=
    fun a hit only => (edges.property a).mpr only none hit
  exact contained_selection_size rows supported

theorem restricted_isolated_mark_only (rows : FiniteListing A) (required : Option B → Prop)
    (isolated : A → Prop) (edges : FixedIsolatedMatrix A (Option B) required isolated) :
    selectionSize (subtypeListing rows (fun a => ¬ isolated a)).elements
      (fun a => ∀ b, ¬ (restrictIsolatedMatrix edges).val a (some b)) =
        selectionSize rows.elements (ColumnOnlyMark edges.val.val) := by
  have supported : ∀ a, ColumnOnlyMark edges.val.val a → ¬ isolated a :=
    fun a only isolatedA => (edges.property a).mpr isolatedA none only.1
  have counts := contained_selection_size rows supported
  have flags : subsetRestriction (fun a => ¬ isolated a) (ColumnOnlyMark edges.val.val) =
      fun a => ∀ b, ¬ (restrictIsolatedMatrix edges).val a (some b) := by
    funext a
    apply propext
    constructor
    · intro only
      exact only.2
    · intro only
      have hit : (restrictIsolatedMatrix edges).val a none :=
        ((nonempty_marked_only_output required (restrictIsolatedMatrix edges) a).mp only).1
      exact ⟨hit, only⟩
  rw [flags] at counts
  exact counts

abbrev IsolatedMarkedColumnStratum (rows : FiniteListing A) (B : Type w)
    (required : Option B → Prop) (isolated : A → Prop) (d o : Nat) :=
  {edges : FixedIsolatedMatrix A (Option B) required isolated //
    selectionSize rows.elements (fun a => edges.val.val a none) = d ∧
      selectionSize rows.elements (ColumnOnlyMark edges.val.val) = o}

noncomputable def restrictIsolatedMarkedStratum (rows : FiniteListing A) (required : Option B → Prop)
    (isolated : A → Prop) (d o : Nat) (edges : IsolatedMarkedColumnStratum rows B required isolated d o) :
    NonemptyMarkedColumnStratum (subtypeListing rows (fun a => ¬ isolated a)) B required d o :=
  ⟨restrictIsolatedMatrix edges.val,
    (restricted_isolated_mark_hits rows required isolated edges.val).trans edges.property.1,
    (restricted_isolated_mark_only rows required isolated edges.val).trans edges.property.2⟩

def extendIsolatedMarkedStratum (rows : FiniteListing A) (required : Option B → Prop)
    (isolated : A → Prop) (d o : Nat)
    (edges : NonemptyMarkedColumnStratum (subtypeListing rows (fun a => ¬ isolated a)) B required d o) :
    IsolatedMarkedColumnStratum rows B required isolated d o := by
  refine ⟨extendIsolatedMatrix edges.val, ?_, ?_⟩
  · rw [← restricted_isolated_mark_hits rows required isolated (extendIsolatedMatrix edges.val),
      restrict_extend_isolated_matrix]
    exact edges.property.1
  · rw [← restricted_isolated_mark_only rows required isolated (extendIsolatedMatrix edges.val),
      restrict_extend_isolated_matrix]
    exact edges.property.2

noncomputable def isolatedMarkedStratumLabels (rows : FiniteListing A) (required : Option B → Prop)
    (isolated : A → Prop) (d o : Nat) :
    LabelIso (IsolatedMarkedColumnStratum rows B required isolated d o)
      (NonemptyMarkedColumnStratum (subtypeListing rows (fun a => ¬ isolated a)) B required d o) where
  forward := restrictIsolatedMarkedStratum rows required isolated d o
  backward := extendIsolatedMarkedStratum rows required isolated d o
  left_inverse := fun edges => Subtype.ext (extend_restrict_isolated_matrix edges.val)
  right_inverse := fun edges => Subtype.ext (restrict_extend_isolated_matrix edges.val)

noncomputable def isolatedMarkedColumnStratumListing (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (isolated : A → Prop) (d o : Nat) :
    FiniteListing (IsolatedMarkedColumnStratum rows B required isolated d o) :=
  subtypeListing (fixedIsolatedMatrixListing rows (optionListing targets) required isolated) _

theorem isolated_marked_column_stratum_count (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (isolated : A → Prop) (d o : Nat) :
    finiteCardinality ⟨isolatedMarkedColumnStratumListing rows targets required isolated d o⟩ =
      finiteCardinality ⟨nonemptyMarkedColumnStratumListing (subtypeListing rows (fun a => ¬ isolated a))
        targets required d o⟩ := by
  let iso := isolatedMarkedStratumLabels rows required isolated d o
  exact cardinality_bijection _ _ iso.forward iso.backward iso.left_inverse iso.right_inverse

theorem isolated_marked_column_stratum_formula (rows : FiniteListing A) (targets : FiniteListing B)
    (required : Option B → Prop) (isolated : A → Prop) (d o : Nat) :
    finiteCardinality ⟨isolatedMarkedColumnStratumListing rows targets required isolated d o⟩ =
      if required none → 0 < d then
        Binomial (rows.elements.length - selectionSize rows.elements isolated) d * Binomial d o *
          CoverageLiftNumber (rows.elements.length - selectionSize rows.elements isolated - o)
            (targets.elements.length - selectionSize targets.elements (fun b => required (some b)))
            (selectionSize targets.elements (fun b => required (some b))) else 0 := by
  have split := subset_and_complement_size rows isolated
  rw [selection_size_listing] at split
  have size : (subtypeListing rows (fun a => ¬ isolated a)).elements.length =
      rows.elements.length - selectionSize rows.elements isolated := by omega
  rw [isolated_marked_column_stratum_count rows targets required isolated d o,
    nonempty_marked_column_stratum_count (subtypeListing rows (fun a => ¬ isolated a)) targets required d o, size]

end ReducibleFlow.Formal

