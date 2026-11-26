module
public import NumericEmptyInventoryTables

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def singletonEquivariantStrongRootedGraph (permutation : LabelIso V V) (header : V)
    (singleton : ∀ vertex, vertex = header) : EquivariantStrongRootedGraph permutation header :=
  ⟨singletonStrongRootedGraph header singleton, fun _ _ => Iff.rfl⟩

theorem equivariant_strong_rooted_graph_singleton_count (vertices : FiniteListing V)
    (permutation : LabelIso V V) (header : V) (singleton : ∀ vertex, vertex = header) :
    finiteCardinality ⟨equivariantStrongRootedGraphListing vertices permutation header⟩ = 1 := by
  apply finite_listing_unique_cardinality (equivariantStrongRootedGraphListing vertices permutation header)
    (singletonEquivariantStrongRootedGraph permutation header singleton)
  intro graph
  exact Subtype.ext (strong_rooted_graph_singleton_unique singleton graph.val)

theorem actual_fixed_header_region_empty_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (empty : ∀ _ : V, False) : ActualFixedHeaderRegionNumber vertices permutation = 1 := by
  have singleton : ∀ vertex : Option V, vertex = none := by
    intro vertex
    cases vertex with
    | none => rfl
    | some vertex => exact False.elim (empty vertex)
  exact equivariant_strong_rooted_graph_singleton_count (optionListing vertices)
    (protectedOptionLabels permutation) none singleton

theorem numeric_fixed_header_table_empty (profile : NumericCycleProfile) (zero : numericCycleProfileWeight profile = 0) :
    numericFixedHeaderTable profile = 1 :=
  actual_fixed_header_region_empty_count _ _ (numeric_cycle_profile_zero_weight_empty profile zero)

theorem empty_numeric_fixed_header_table : numericFixedHeaderTable emptyNumericCycleProfile = 1 :=
  numeric_fixed_header_table_empty emptyNumericCycleProfile empty_numeric_cycle_profile_weight

end ReducibleFlow.Formal

