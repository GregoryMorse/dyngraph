module
public import ColorPopulationAssignments
public import WeightedPiTagGrouping
public import GraphMassWeights

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {I : Type w}

open Classical

abbrev ColorPopulationVector (vertices : FiniteListing V) (I : Type w) :=
  I → Fin (vertices.elements.length + 1)

noncomputable def colorPopulationVector (vertices : FiniteListing V) (tag : V → I) :
    ColorPopulationVector vertices I := fun i =>
  ⟨(tagFiberListing vertices tag i).elements.length, by
    change (subtypeListing vertices (fun v => tag v = i)).elements.length < vertices.elements.length + 1
    rw [selection_size_listing]
    exact Nat.lt_succ_of_le (selection_size_bound _ _)⟩

noncomputable def colorPopulationVectorListing (vertices : FiniteListing V) (classes : FiniteListing I) :
    FiniteListing (ColorPopulationVector vertices I) :=
  generalPiListing classes (fun _ => finListing (vertices.elements.length + 1))

theorem color_population_vector_eq_iff (vertices : FiniteListing V) (first second : V → I) :
    colorPopulationVector vertices first = colorPopulationVector vertices second ↔
      ∀ i, (tagFiberListing vertices first i).elements.length =
        (tagFiberListing vertices second i).elements.length :=
  ⟨fun same i => congrArg Fin.val (congrFun same i), fun sizes => funext (fun i => Fin.ext (sizes i))⟩

/-- Impossible population vectors have coefficient zero. For a realized
vector the displayed coefficient is the exact multinomial quotient. -/
noncomputable def colorPopulationVectorCoefficient (vertices : FiniteListing V)
    (classes : FiniteListing I) (counts : ColorPopulationVector vertices I) : Nat :=
  if ∃ tag : V → I, colorPopulationVector vertices tag = counts then
    Factorial vertices.elements.length / (classes.elements.map (fun i => Factorial (counts i).val)).prod
  else 0

theorem color_population_vector_multiplicity (vertices : FiniteListing V) (classes : FiniteListing I)
    (counts : ColorPopulationVector vertices I) :
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tag =>
      if colorPopulationVector vertices tag = counts then (1 : Int) else 0)).sum =
        (colorPopulationVectorCoefficient vertices classes counts : Int) := by
  by_cases represented : ∃ tag : V → I, colorPopulationVector vertices tag = counts
  · obtain ⟨reference, realized⟩ := represented
    rw [colorPopulationVectorCoefficient, if_pos ⟨reference, realized⟩, ← realized]
    have masks : (fun tag : V → I => decide (colorPopulationVector vertices tag = colorPopulationVector vertices reference)) =
        (fun tag : V → I => decide (∀ i, (tagFiberListing vertices reference i).elements.length =
          (tagFiberListing vertices tag i).elements.length)) := by
      funext tag
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun equal => (color_population_vector_eq_iff vertices reference tag).mp equal.symm,
        fun sizes => ((color_population_vector_eq_iff vertices reference tag).mpr sizes).symm⟩
    rw [sum_map_indicator_filter_integer, Int.mul_one, masks]
    change (selectionSize (generalPiListing vertices (fun _ => classes)).elements
      (fun tag => ∀ i, (tagFiberListing vertices reference i).elements.length =
        (tagFiberListing vertices tag i).elements.length) : Int) = _
    rw [← selection_size_listing]
    change ((colorPopulationAssignmentListing vertices classes reference).elements.length : Int) = _
    rw [color_population_assignment_multinomial]
    rfl
  · rw [colorPopulationVectorCoefficient, if_neg represented]
    have missing : ∀ tag : V → I, colorPopulationVector vertices tag ≠ counts :=
      fun tag same => represented ⟨tag, same⟩
    have zero := congrArg List.sum (List.map_congr_left
      (l := (generalPiListing vertices (fun _ => classes)).elements) (fun tag _ =>
        (show (if colorPopulationVector vertices tag = counts then (1 : Int) else 0) = 0 from
          if_neg (missing tag))))
    exact zero.trans (sum_map_zero_integer _)

/-- Exact replacement of all labeled class assignments by population
vectors and their multinomial coefficients, for an arbitrary future value. -/
theorem color_population_vector_weighted_grouping (vertices : FiniteListing V) (classes : FiniteListing I)
    (value : ColorPopulationVector vertices I → Int) :
    ((generalPiListing vertices (fun _ => classes)).elements.map (fun tag =>
      value (colorPopulationVector vertices tag))).sum =
        ((colorPopulationVectorListing vertices classes).elements.map (fun counts =>
          (colorPopulationVectorCoefficient vertices classes counts : Int) * value counts)).sum := by
  have grouped := weighted_tag_grouping_integer (generalPiListing vertices (fun _ => classes)).elements
    (colorPopulationVectorListing vertices classes) (colorPopulationVector vertices)
    (fun _ => (1 : Int)) value
  simp only [Int.one_mul] at grouped
  refine grouped.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro counts _
  rw [color_population_vector_multiplicity]

theorem color_population_product_integer_cast {A : Type u} (labels : List A) (weight : A → Nat) :
    ((labels.map weight).prod : Int) = (labels.map (fun a => (weight a : Int))).prod := by
  induction labels with
  | nil => rfl
  | cons a labels ih =>
    simp only [List.map_cons, List.prod_cons, Int.natCast_mul, ih]

/-- Products of per-cell multiplicities depend only on the population
vector, with one exponent for each actual cell class. -/
theorem color_population_product_by_vector (vertices : FiniteListing V) (classes : FiniteListing I)
    (tag : V → I) (weight : I → Nat) :
    (vertices.elements.map (fun v => weight (tag v))).prod =
      (classes.elements.map (fun i => weight i ^ (colorPopulationVector vertices tag i).val)).prod := by
  rw [product_group_by_tag vertices.elements classes tag weight]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  have size := selection_size_listing vertices (fun v => tag v = i)
  change (tagFiberListing vertices tag i).elements.length =
    (vertices.elements.filter (fun v => decide (tag v = i))).length at size
  exact congrArg (fun n => weight i ^ n) size.symm

end ReducibleFlow.Formal

