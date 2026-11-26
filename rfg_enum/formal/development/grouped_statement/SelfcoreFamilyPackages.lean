module
public import SelfcoreFamilyModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def selfcoreLiteralEquiv {V : Type} (vertices : FiniteListing V) (first second : V) :
    SelfcoreGraph V first second ≃ OeisLabeledSelfcoreFamily V first second where
  toFun graph := ⟨graph.val, graph.property.1, graph.property.2.1,
    (oeis_unique_cycle_headers_hu_iff (graph.property.2.1 first)).mpr
      (collapse_hu graph.property.2.2.1),
    (oeis_unique_cycle_headers_hu_iff (graph.property.2.1 second)).mpr
      (collapse_hu graph.property.2.2.2.1), graph.property.2.2.2.2⟩
  invFun graph := ⟨graph.val, graph.property.1, graph.property.2.1,
    (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 first)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 first)).mp graph.property.2.2.1),
    (finite_collapse_iff_hu vertices.elements vertices.complete (graph.property.2.1 second)).mpr
      ((oeis_unique_cycle_headers_hu_iff (graph.property.2.1 second)).mp graph.property.2.2.2.1),
    graph.property.2.2.2.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

theorem selfcore_literal_card {V : Type} (vertices : FiniteListing V) (first second : V) :
    Nat.card (SelfcoreGraph V first second) =
      finiteCardinality ⟨oeisLabeledSelfcoreFamilyListing vertices first second⟩ :=
  (Nat.card_congr (selfcoreLiteralEquiv vertices first second)).trans
    (native_card_eq_nat_card _).symm

theorem selfcore_output_native : SelfcoreOutput selfcoreCount := by
  intro n
  by_cases domain : 2 ≤ n
  · rw [selfcoreCount, ite_eq_left domain, selfcore_source_actual_ALL_orders_native_export n domain]
    rw [Int.toNat_natCast]
    rw [dite_eq_left domain, selfcore_literal_card (finListing n)]
    exact (dite_eq_left domain : OeisLabeledSelfcoreNumber n = _)
  · simp only [selfcoreCount, ite_eq_right domain, dite_eq_right domain]

theorem selfcore_output_unique (candidate : Nat → Nat) (specified : SelfcoreOutput candidate) :
    candidate = selfcoreCount := by
  funext n
  exact (specified n).trans (selfcore_output_native n).symm

theorem selfcore_count_all_labels (V : Type) [Finite V] (first second : V)
    (different : second ≠ first) :
    selfcoreCount (Nat.card V) = Nat.card (SelfcoreGraph V first second) := by
  let vertices := ordinaryListing V
  have domain : 2 ≤ Nat.card V := by
    rw [listing_nat_card vertices]
    exact selfcore_fat_seed_listing_length_at_least_two vertices first ⟨second, different⟩
  have native := selfcore_source_actual_ALL_orders_native_literal_graph_export vertices different
  rw [← listing_nat_card vertices] at native
  rw [selfcoreCount, ite_eq_left domain, native, Int.toNat_natCast]
  exact (selfcore_literal_card vertices first second).symm

theorem selfcore_family_package : SelfcoreFamilySpecification :=
  ⟨selfcore_output_native, selfcore_count_all_labels⟩

#print axioms selfcore_literal_card
#print axioms selfcore_output_native
#print axioms selfcore_output_unique
#print axioms selfcore_family_package

end ReducibleFlow.Statement
