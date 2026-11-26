module
public import MarkedDegreeCovers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def SelectedOnlyMark (chosen : Option V → Prop) : Prop := chosen none ∧ ∀ v, ¬ chosen (some v)

theorem selection_size_zero_iff_absent (vertices : FiniteListing V) (chosen : V → Prop) :
    selectionSize vertices.elements chosen = 0 ↔ ∀ v, ¬ chosen v := by
  constructor
  · intro zero v
    exact selection_size_zero_no_member zero (vertices.complete v)
  · intro absent
    unfold selectionSize
    have empty : vertices.elements.filter (fun v => decide (chosen v)) = [] :=
      List.filter_eq_nil_iff.mpr (fun v _ => by simp [absent v])
    rw [empty]
    rfl

theorem selected_only_mark_iff_degree_one (vertices : FiniteListing V) (chosen : Option V → Prop) :
    SelectedOnlyMark chosen ↔ chosen none ∧ selectionSize (optionListing vertices).elements chosen = 1 := by
  have size := selection_size_option_split vertices chosen
  constructor
  · rintro ⟨hit, only⟩
    refine ⟨hit, ?_⟩
    have empty := (selection_size_zero_iff_absent vertices (fun v => chosen (some v))).mpr only
    rw [if_pos hit, empty] at size
    exact size
  · rintro ⟨hit, degree⟩
    refine ⟨hit, ?_⟩
    rw [if_pos hit, degree] at size
    have empty : selectionSize vertices.elements (fun v => chosen (some v)) = 0 := by omega
    exact (selection_size_zero_iff_absent vertices _).mp empty

theorem selected_only_mark_decide (vertices : FiniteListing V) (chosen : Option V → Prop) :
    decide (SelectedOnlyMark chosen) =
      (decide (chosen none) && decide (selectionSize (optionListing vertices).elements chosen = 1)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  exact selected_only_mark_iff_degree_one vertices chosen

theorem marked_degree_cover_monopoly_bit (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s : Bool) (cover : MarkedDegreeCover vertices required d s) :
    decide (SelectedOnlyMark cover.val.val) = (s && decide (d = 1)) := by
  rw [selected_only_mark_decide vertices cover.val.val, cover.property.1, cover.property.2]

abbrev MarkedMonopolyDegreeCover (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s q : Bool) :=
  {cover : CoverPredicate required // selectionSize (optionListing vertices).elements cover.val = d ∧
    decide (cover.val none) = s ∧ decide (SelectedOnlyMark cover.val) = q}

noncomputable def markedMonopolyDegreeCoverListing (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s q : Bool) : FiniteListing (MarkedMonopolyDegreeCover vertices required d s q) :=
  subtypeListing (coverPredicateListing (optionListing vertices) required) _

def forgetMarkedCoverMonopoly (vertices : FiniteListing V) (required : Option V → Prop) (d : Nat) (s q : Bool)
    (cover : MarkedMonopolyDegreeCover vertices required d s q) : MarkedDegreeCover vertices required d s :=
  ⟨cover.val, cover.property.1, cover.property.2.1⟩

def restoreMarkedCoverMonopoly (vertices : FiniteListing V) (required : Option V → Prop) (d : Nat) (s q : Bool)
    (compatible : q = (s && decide (d = 1))) (cover : MarkedDegreeCover vertices required d s) :
    MarkedMonopolyDegreeCover vertices required d s q :=
  ⟨cover.val, cover.property.1, cover.property.2,
    (marked_degree_cover_monopoly_bit vertices required d s cover).trans compatible.symm⟩

theorem marked_monopoly_degree_cover_count (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s q : Bool) :
    finiteCardinality ⟨markedMonopolyDegreeCoverListing vertices required d s q⟩ =
      if q = (s && decide (d = 1)) then finiteCardinality ⟨markedDegreeCoverListing vertices required d s⟩ else 0 := by
  by_cases compatible : q = (s && decide (d = 1))
  · rw [if_pos compatible]
    exact cardinality_bijection _ _ (forgetMarkedCoverMonopoly vertices required d s q)
      (restoreMarkedCoverMonopoly vertices required d s q compatible)
      (fun _ => Subtype.ext rfl) (fun _ => rfl)
  · rw [if_neg compatible]
    apply cardinality_empty
    intro cover
    have forced := marked_degree_cover_monopoly_bit vertices required d s
      (forgetMarkedCoverMonopoly vertices required d s q cover)
    change decide (SelectedOnlyMark cover.val.val) = (s && decide (d = 1)) at forced
    rw [cover.property.2.2] at forced
    exact compatible forced

theorem marked_monopoly_degree_cover_indicator_count (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s q : Bool) :
    ((coverPredicateListing (optionListing vertices) required).elements.map (fun cover =>
      if selectionSize (optionListing vertices).elements cover.val = d ∧ decide (cover.val none) = s ∧
        decide (SelectedOnlyMark cover.val) = q then (1 : Int) else 0)).sum =
      (finiteCardinality ⟨markedMonopolyDegreeCoverListing vertices required d s q⟩ : Int) :=
  finite_listing_indicator_count_integer (coverPredicateListing (optionListing vertices) required) _

end ReducibleFlow.Formal

