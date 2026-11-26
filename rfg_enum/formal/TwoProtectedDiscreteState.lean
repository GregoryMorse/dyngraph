module
public import TwoProtectedDiscreteKernel

@[expose] public section

/-! Original ordinary labels in the discrete protected quotient, and
their literal two-mark list coordinates. Protected roots are removed
as physical vertices, independently of equality of their mass values. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def discreteTwoProtectedOrdinaryLabels (a b : V) :
    LabelIso (OrdinaryTwoMark a b)
      (OrdinaryTwoMark (Quotient.mk (discretePartition V) a) (Quotient.mk (discretePartition V) b)) :=
  restrictedLabelIso (discreteMassQuotientLabels V) (fun v => v ≠ a ∧ v ≠ b)
    (fun block => block ≠ Quotient.mk (discretePartition V) a ∧ block ≠ Quotient.mk (discretePartition V) b)
    (fun _vertex => ⟨fun different => ⟨fun same => different.1 (Quotient.exact same),
      fun same => different.2 (Quotient.exact same)⟩,
      fun different => ⟨fun same => different.1 (congrArg (Quotient.mk (discretePartition V)) same),
        fun same => different.2 (congrArg (Quotient.mk (discretePartition V)) same)⟩⟩)

theorem discrete_two_protected_ordinary_state (vertices : FiniteListing V) (mass : V → Nat) (a b : V) :
    twoProtectedOrdinaryMassState vertices (discretePartition V) a b
      (fun block => (discretePartitionMassVector vertices mass block).val) =
      sortedMassList ((ordinaryTwoMarkListing vertices a b).elements.map (fun vertex => mass vertex.val)) := by
  let source := ordinaryTwoMarkListing vertices a b
  let target := ordinaryTwoMarkListing (quotientListing vertices (discretePartition V))
    (Quotient.mk (discretePartition V) a) (Quotient.mk (discretePartition V) b)
  have perm := (label_iso_listing_permutation source target (discreteTwoProtectedOrdinaryLabels a b)).map
    (fun block => (discretePartitionMassVector vertices mass block.val).val)
  simp only [List.map_map, Function.comp_def] at perm
  have values : source.elements.map (fun vertex =>
      (discretePartitionMassVector vertices mass ((discreteTwoProtectedOrdinaryLabels a b).forward vertex).val).val) =
      source.elements.map (fun vertex => mass vertex.val) :=
    List.map_congr_left (fun vertex _ => discrete_mass_partition_vector_value vertices mass vertex.val)
  rw [values] at perm
  exact sorted_mass_permutation_equal perm.symm

def twoProtectedLiteralOrdinaryLabels (V : Type u) :
    LabelIso V (OrdinaryTwoMark (none : TwoMarkCoordinates V) (some none)) where
  forward v := ⟨some (some v), by simp, by simp⟩
  backward vertex := match vertex with
    | ⟨none, different⟩ => False.elim (different.1 rfl)
    | ⟨some none, different⟩ => False.elim (different.2 rfl)
    | ⟨some (some v), _⟩ => v
  left_inverse _ := rfl
  right_inverse vertex := by
    rcases vertex with ⟨vertex, different⟩
    cases vertex with
    | none => exact False.elim (different.1 rfl)
    | some vertex =>
      cases vertex with
      | none => exact False.elim (different.2 rfl)
      | some v => rfl

theorem literal_two_protected_ordinary_mass_word (vertices : FiniteListing V) (mass : V → Nat) (a b : Nat) :
    sortedMassList ((ordinaryTwoMarkListing (twoMarkVertices vertices) none (some none)).elements.map
      (fun vertex => twoMarkMass a b mass vertex.val)) = sortedMassList (vertices.elements.map mass) := by
  have perm := (label_iso_listing_permutation vertices
    (ordinaryTwoMarkListing (twoMarkVertices vertices) none (some none))
    (twoProtectedLiteralOrdinaryLabels V)).map (fun vertex => twoMarkMass a b mass vertex.val)
  simp only [List.map_map, Function.comp_def, twoProtectedLiteralOrdinaryLabels, twoMarkMass, protectedMass] at perm
  exact sorted_mass_permutation_equal perm.symm

end ReducibleFlow.Formal

