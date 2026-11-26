module
public import MarkedDAGSourceColumns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {B : Type w}

open Classical

def optionSumRootLabels : LabelIso (Option B) (Sum Unit B) where
  forward := fun vertex => match vertex with
    | none => .inl ()
    | some b => .inr b
  backward := fun vertex => match vertex with
    | .inl _ => none
    | .inr b => some b
  left_inverse := by intro vertex; cases vertex <;> rfl
  right_inverse := by intro vertex; cases vertex with
    | inl root => cases root; rfl
    | inr b => rfl

theorem selection_size_option_split (vertices : FiniteListing B) (selected : Option B → Prop) :
    selectionSize (optionListing vertices).elements selected =
      (if selected none then 1 else 0) + selectionSize vertices.elements (fun b => selected (some b)) := by
  have split := selection_size_marked_relabel (optionListing vertices) (sumListing unitListing vertices)
    optionSumRootLabels selected (Sum.elim (fun _ => selected none) (fun b => selected (some b)))
    (by intro vertex; cases vertex <;> rfl)
  rw [selection_size_marked_sum] at split
  by_cases marked : selected none <;> simpa [selectionSize, unitListing, marked] using split

theorem marked_dag_ordinary_sources (vertices : FiniteListing B) (E : Option B → Option B → Prop) :
    selectionSize vertices.elements (fun b => Source E (some b)) =
      selectionSize (optionListing vertices).elements (Source E) -
        (if graphInDegree (optionListing vertices) E none = 0 then 1 else 0) := by
  have split := selection_size_option_split vertices (Source E)
  rw [← graph_in_degree_zero_iff_source (optionListing vertices) E none] at split
  by_cases zero : graphInDegree (optionListing vertices) E none = 0 <;>
    simp only [zero, if_true, if_false] at split ⊢ <;> omega

theorem marked_dag_ordinary_free_targets (vertices : FiniteListing B) (E : Option B → Option B → Prop) :
    vertices.elements.length - selectionSize vertices.elements (fun b => Source E (some b)) =
      ((optionListing vertices).elements.length - 1) -
        (selectionSize (optionListing vertices).elements (Source E) -
          (if graphInDegree (optionListing vertices) E none = 0 then 1 else 0)) := by
  rw [marked_dag_ordinary_sources, option_listing_size, Nat.add_sub_cancel]

theorem column_only_mark_iff (edges : A → Option B → Prop) (a : A) :
    ColumnOnlyMark edges a ↔ edges a none ∧ ∀ b, edges a b → b = none := by
  constructor
  · rintro ⟨hit, only⟩
    refine ⟨hit, ?_⟩
    intro b edge
    cases b with
    | none => rfl
    | some b => exact False.elim (only b edge)
  · rintro ⟨hit, only⟩
    refine ⟨hit, ?_⟩
    intro b edge
    have impossible := only (some b) edge
    cases impossible

theorem column_only_mark_selection_size (rows : FiniteListing A) (edges : A → Option B → Prop) :
    selectionSize rows.elements (ColumnOnlyMark edges) =
      selectionSize rows.elements (fun a => edges a none ∧ ∀ b, edges a b → b = none) := by
  have flags : ColumnOnlyMark edges = (fun a => edges a none ∧ ∀ b, edges a b → b = none) :=
    funext (fun a => propext (column_only_mark_iff edges a))
  rw [flags]

end ReducibleFlow.Formal

