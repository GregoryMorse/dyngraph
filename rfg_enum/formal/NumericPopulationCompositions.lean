module
public import NumericMultinomialWeights
public import ForestMassBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

abbrev NumericPopulationVector (total : Nat) (I : Type u) := I → Fin (total + 1)

abbrev NumericPopulationRow (total : Nat) (classes : FiniteListing I) :=
  {counts : NumericPopulationVector total I //
    (classes.elements.map (fun i => (counts i).val)).sum = total}

abbrev NumericCompositionRow (total : Nat) (classes : FiniteListing I) :=
  {parts : List Nat // parts ∈ numericWeakCompositions classes.elements.length total}

/-- Explicit ordinal decoding of one generated weak-composition row. -/
def numericCompositionVector [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) : NumericPopulationVector total I := fun i =>
  let bound : classes.elements.idxOf i < row.val.length := by
    rw [((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).1]
    exact List.idxOf_lt_length_of_mem (classes.complete i)
  ⟨row.val[classes.elements.idxOf i]'bound, by
    have member : row.val[classes.elements.idxOf i]'bound ∈ row.val := List.getElem_mem bound
    have below := nat_member_le_list_sum member
    rw [((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).2] at below
    omega⟩

theorem numeric_composition_vector_parts [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) :
    (classes.elements.map (fun i => (numericCompositionVector total classes row i).val)) = row.val := by
  apply List.ext_getElem
  · rw [List.length_map]
    exact ((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).1.symm
  · intro k first second
    have bounded : k < classes.elements.length := by simpa only [List.length_map] using first
    simp only [List.getElem_map, numericCompositionVector, classes.nodup.idxOf_getElem k bounded]

def numericCompositionPopulation [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) : NumericPopulationRow total classes :=
  ⟨numericCompositionVector total classes row, by
    rw [numeric_composition_vector_parts]
    exact ((numeric_weak_compositions_mem classes.elements.length total row.val).mp row.property).2⟩

def numericPopulationParts (total : Nat) (classes : FiniteListing I)
    (counts : NumericPopulationRow total classes) : NumericCompositionRow total classes :=
  ⟨classes.elements.map (fun i => (counts.val i).val),
    (numeric_weak_compositions_mem classes.elements.length total _).mpr
      ⟨List.length_map (fun i => (counts.val i).val), counts.property⟩⟩

theorem numeric_composition_population_inverse [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) :
    numericPopulationParts total classes (numericCompositionPopulation total classes row) = row :=
  Subtype.ext (numeric_composition_vector_parts total classes row)

theorem numeric_population_parts_inverse [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (counts : NumericPopulationRow total classes) :
    numericCompositionPopulation total classes (numericPopulationParts total classes counts) = counts := by
  apply Subtype.ext
  funext i
  apply Fin.ext
  have slot := List.idxOf_lt_length_of_mem (classes.complete i)
  have mappedSlot : classes.elements.idxOf i <
      (classes.elements.map (fun c => (counts.val c).val)).length := by
    rw [List.length_map]
    exact slot
  calc
    _ = (classes.elements.map (fun c => (counts.val c).val))[classes.elements.idxOf i]'mappedSlot := rfl
    _ = (counts.val i).val := by rw [List.getElem_map, List.getElem_idxOf slot]

def numericCompositionPopulationLabels [DecidableEq I] (total : Nat) (classes : FiniteListing I) :
    LabelIso (NumericCompositionRow total classes) (NumericPopulationRow total classes) where
  forward := numericCompositionPopulation total classes
  backward := numericPopulationParts total classes
  left_inverse := numeric_composition_population_inverse total classes
  right_inverse := numeric_population_parts_inverse total classes

def numericCompositionRowListing (total : Nat) (classes : FiniteListing I) :
    FiniteListing (NumericCompositionRow total classes) where
  elements := (numericWeakCompositions classes.elements.length total).attach
  nodup := by
    have mapped : ((numericWeakCompositions classes.elements.length total).attach.map Subtype.val).Nodup := by
      rw [List.attach_map_subtype_val]
      exact numeric_weak_compositions_nodup classes.elements.length total
    exact List.Pairwise.of_map Subtype.val (fun first second different same =>
      different (congrArg Subtype.val same)) mapped
  complete := List.mem_attach _

/-- A computable duplicate-free complete listing of precisely the
row-sum-valid vectors, using the production composition generator. -/
def numericPopulationRowListing [DecidableEq I] (total : Nat) (classes : FiniteListing I) :
    FiniteListing (NumericPopulationRow total classes) where
  elements := (numericCompositionRowListing total classes).elements.map (numericCompositionPopulation total classes)
  nodup := by
    apply List.Pairwise.map (numericCompositionPopulation total classes) _ (numericCompositionRowListing total classes).nodup
    intro first second different same
    apply different
    have decoded := congrArg (numericPopulationParts total classes) same
    rw [numeric_composition_population_inverse, numeric_composition_population_inverse] at decoded
    exact decoded
  complete counts := List.mem_map.mpr ⟨numericPopulationParts total classes counts,
    (numericCompositionRowListing total classes).complete _, numeric_population_parts_inverse total classes counts⟩

theorem numeric_population_row_listing_length [DecidableEq I] (total : Nat) (classes : FiniteListing I) :
    (numericPopulationRowListing total classes).elements.length =
      (numericWeakCompositions classes.elements.length total).length := by
  simp only [numericPopulationRowListing, List.length_map, numericCompositionRowListing, List.length_attach]

theorem numeric_composition_population_weight [DecidableEq I] (total : Nat) (classes : FiniteListing I)
    (row : NumericCompositionRow total classes) :
    numericColorPopulationCoefficient total classes.elements
      (fun i => ((numericCompositionPopulation total classes row).val i).val) =
      numericSequentialMultinomial total row.val := by
  unfold numericColorPopulationCoefficient
  rw [if_pos (numericCompositionPopulation total classes row).property]
  have denominator := congrArg (fun parts : List Nat => (parts.map Factorial).prod)
    (numeric_composition_vector_parts total classes row)
  rw [List.map_map] at denominator
  change (classes.elements.map (fun i =>
    Factorial ((numericCompositionPopulation total classes row).val i).val)).prod =
      (row.val.map Factorial).prod at denominator
  rw [denominator]
  exact (numeric_composition_sequential_weight classes.elements.length total row.val row.property).symm

end ReducibleFlow.Formal

