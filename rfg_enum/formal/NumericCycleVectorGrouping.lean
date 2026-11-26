module
public import NumericConvolutionProfileInvariance

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def numericCycleSelectionBinomial (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) : Int :=
  ((finListing (profile.bound + 1)).elements.map (fun length =>
    (Binomial (profile.multiplicity length.val) (selected length).val : Int))).prod

theorem numeric_cycle_selection_binomial_model (profile : NumericCycleProfile) (selected : NumericCycleSelectionVector profile) :
    ((finListing (profile.bound + 1)).elements.map (fun length =>
      (Binomial (tagFiberListing (numericCycleProfileIndexListing profile) (fun index => index.fst) length).elements.length
        (((numericCycleSelectionVectorLabels profile).forward selected) length).val : Int))).prod =
      numericCycleSelectionBinomial profile selected := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro length _
  exact congrArg (fun population => (Binomial population (selected length).val : Int))
    (numeric_cycle_profile_fin_fiber profile length)

theorem numeric_cycle_vector_histogram_sum (profile : NumericCycleProfile)
    (value : FiberSelectionVector (numericCycleProfileIndexListing profile) (fun index => index.fst) → Int)
    (numericValue : NumericCycleSelectionVector profile → Int)
    (same : ∀ selected, value ((numericCycleSelectionVectorLabels profile).forward selected) = numericValue selected) :
    ((fiberSelectionVectorListing (numericCycleProfileIndexListing profile) (finListing (profile.bound + 1))
      (fun index => index.fst)).elements.map (fun counts =>
        ((finListing (profile.bound + 1)).elements.map (fun length =>
          (Binomial (tagFiberListing (numericCycleProfileIndexListing profile) (fun index => index.fst) length).elements.length
            (counts length).val : Int))).prod * value counts)).sum =
      ((numericCycleSelectionVectorListing profile).elements.map (fun selected =>
        numericCycleSelectionBinomial profile selected * numericValue selected)).sum := by
  let firstWeight := fun selected : NumericCycleSelectionVector profile =>
    numericCycleSelectionBinomial profile selected * numericValue selected
  let secondWeight := fun counts : FiberSelectionVector (numericCycleProfileIndexListing profile) (fun index => index.fst) =>
    ((finListing (profile.bound + 1)).elements.map (fun length =>
      (Binomial (tagFiberListing (numericCycleProfileIndexListing profile) (fun index => index.fst) length).elements.length
        (counts length).val : Int))).prod * value counts
  have terms : ∀ selected, secondWeight ((numericCycleSelectionVectorLabels profile).forward selected) = firstWeight selected := by
    intro selected
    dsimp only [firstWeight, secondWeight]
    exact congr (congrArg Int.mul (numeric_cycle_selection_binomial_model profile selected)) (same selected)
  exact (weighted_sum_relabel_integer (numericCycleSelectionVectorListing profile)
    (fiberSelectionVectorListing (numericCycleProfileIndexListing profile) (finListing (profile.bound + 1)) (fun index => index.fst))
    (numericCycleSelectionVectorLabels profile) firstWeight secondWeight (fun selected => (terms selected).symm)).symm

theorem numeric_cycle_profile_vertices_nonempty (profile : NumericCycleProfile) (positive : 0 < numericCycleProfileWeight profile) :
    Nonempty (NumericCycleProfileVertex profile) := by
  by_cases inhabited : Nonempty (NumericCycleProfileVertex profile)
  · exact inhabited
  · have empty := finite_listing_empty (numericCycleProfileVertexListing profile) (fun vertex => inhabited ⟨vertex⟩)
    have length := congrArg List.length empty
    rw [numeric_cycle_profile_vertex_weight] at length
    change numericCycleProfileWeight profile = 0 at length
    omega

end ReducibleFlow.Formal

