module
public import EndpointSelectionProfileFibers

@[expose] public section

/-! Exact cycle-binomial/class-weight normalization by BOTH full maps
between the same original permutation/subset population and its actual
sized cut-profile population. All profiles and empty cases included. -/
namespace ReducibleFlow.Formal

variable {V : Type}

abbrev EndpointCycleSelectionClass (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) :=
  (permutation : TagFiber (PermutationOrbitInventory vertices) profile.multiplicity) ×
    {choice : InvariantPredicate permutation.val // (actualMarkedNumericProfile vertices permutation.val choice).multiplicity =
      (numericCycleSelectedProfile profile vector).multiplicity}

noncomputable def endpointCycleSelectionClassListing (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) : FiniteListing (EndpointCycleSelectionClass vertices profile vector) :=
  sigmaListing (tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity)
    (fun permutation => endpointSelectedProfileFiberListing vertices permutation.val (numericCycleSelectedProfile profile vector))

theorem endpoint_cycle_selection_whole_class_factor (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) (size : vertices.elements.length = numericCycleProfileWeight profile) :
    (finiteCardinality ⟨endpointCycleSelectionClassListing vertices profile vector⟩ : Int) =
      (arithmeticCycleClassWeight profile : Int) * numericCycleSelectionBinomial profile vector := by
  let permutations := tagFiberListing (labelIsoListing vertices) (PermutationOrbitInventory vertices) profile.multiplicity
  let fibers := fun permutation : TagFiber (PermutationOrbitInventory vertices) profile.multiplicity =>
    endpointSelectedProfileFiberListing vertices permutation.val (numericCycleSelectedProfile profile vector)
  have expanded := weighted_sigma_sum_integer permutations fibers (fun _ => (1 : Int))
  have rows := congrArg List.sum (List.map_congr_left (l := permutations.elements) (fun permutation _ =>
    (finite_listing_ones_integer (fibers permutation)).trans
      (endpoint_whole_selected_profile_binomial_count vertices permutation.val profile vector permutation.property)))
  have weight := permutation_inventory_weight_of_profile_size vertices profile size
  change permutations.elements.length = arithmeticCycleClassWeight profile at weight
  have constant := (finite_listing_constant_integer permutations (numericCycleSelectionBinomial profile vector)).trans
    ((congrArg (fun n : Nat => numericCycleSelectionBinomial profile vector * (n : Int))
      ((cardinality_from_listing _ permutations).trans weight)).trans (Int.mul_comm _ _))
  exact (finite_listing_ones_integer (endpointCycleSelectionClassListing vertices profile vector)).symm.trans
    (expanded.trans (rows.trans constant))

noncomputable def endpointCycleSelectionClassToCut (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) (data : EndpointCycleSelectionClass vertices profile vector) :
    Sigma (fun selected : {selected : V → Prop // selectionSize vertices.elements selected =
      numericCycleProfileWeight (numericCycleSelectedProfile profile vector)} =>
      GgfCutProfilePermutation vertices selected.val (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector)) := by
  let selected := data.snd.val
  have selectedSize : selectionSize vertices.elements selected.val = numericCycleProfileWeight (numericCycleSelectedProfile profile vector) :=
    (selection_size_listing vertices selected.val).symm.trans
      ((actual_permutation_numeric_profile_weight (subtypeListing vertices selected.val) (invariantSubsetPermutation data.fst.val selected)).symm.trans
        (numeric_cycle_profile_weight_invariant (actualMarkedNumericProfile vertices data.fst.val selected)
          (numericCycleSelectedProfile profile vector) data.snd.property))
  have restInventory : PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ selected.val v))
      (invariantSubsetPermutation data.fst.val (complementInvariantPredicate data.fst.val selected)) =
        (numericCycleRemainderProfile profile vector).multiplicity := by
    funext length
    have actual := invariant_selection_cycle_inventory_split vertices data.fst.val selected length
    have whole := congrArg (fun f : Nat → Nat => f length) data.fst.property
    have marked := congrArg (fun f : Nat → Nat => f length) data.snd.property
    change PermutationOrbitInventory (subtypeListing vertices selected.val)
      (invariantSubsetPermutation data.fst.val selected) length = (numericCycleSelectedProfile profile vector).multiplicity length at marked
    have numeric := numeric_selection_profile_multiplicity_split profile vector length
    omega
  exact ⟨⟨selected.val, selectedSize⟩,
    ⟨⟨data.fst.val, selected.property⟩, data.snd.property, restInventory⟩⟩

noncomputable def endpointCutToCycleSelectionClass (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile)
    (data : Sigma (fun selected : {selected : V → Prop // selectionSize vertices.elements selected =
      numericCycleProfileWeight (numericCycleSelectedProfile profile vector)} =>
      GgfCutProfilePermutation vertices selected.val (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector))) :
    EndpointCycleSelectionClass vertices profile vector := by
  have parentInventory : PermutationOrbitInventory vertices data.snd.val.val = profile.multiplicity :=
    (ggf_cut_profile_whole_inventory vertices data.fst.val _ _ data.snd).trans
      (funext (numeric_selection_profile_multiplicity_split profile vector))
  exact ⟨⟨data.snd.val.val, parentInventory⟩, ⟨ggfCutPermutationSelected data.snd.val, data.snd.property.1⟩⟩

theorem endpoint_cycle_class_cut_inverse (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) (data : EndpointCycleSelectionClass vertices profile vector) :
    endpointCutToCycleSelectionClass vertices profile vector (endpointCycleSelectionClassToCut vertices profile vector data) = data := rfl

theorem endpoint_cut_cycle_class_inverse (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile)
    (data : Sigma (fun selected : {selected : V → Prop // selectionSize vertices.elements selected =
      numericCycleProfileWeight (numericCycleSelectedProfile profile vector)} =>
      GgfCutProfilePermutation vertices selected.val (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector))) :
    endpointCycleSelectionClassToCut vertices profile vector (endpointCutToCycleSelectionClass vertices profile vector data) = data := rfl

noncomputable def endpointCycleSelectionClassCutLabels (vertices : FiniteListing V) (profile : NumericCycleProfile)
    (vector : NumericCycleSelectionVector profile) :
    LabelIso (EndpointCycleSelectionClass vertices profile vector)
      (Sigma (fun selected : {selected : V → Prop // selectionSize vertices.elements selected =
        numericCycleProfileWeight (numericCycleSelectedProfile profile vector)} =>
        GgfCutProfilePermutation vertices selected.val (numericCycleSelectedProfile profile vector) (numericCycleRemainderProfile profile vector))) where
  forward := endpointCycleSelectionClassToCut vertices profile vector
  backward := endpointCutToCycleSelectionClass vertices profile vector
  left_inverse := endpoint_cycle_class_cut_inverse vertices profile vector
  right_inverse := endpoint_cut_cycle_class_inverse vertices profile vector

theorem endpoint_cycle_class_binomial_normalization (profile : NumericCycleProfile) (vector : NumericCycleSelectionVector profile) :
    (arithmeticCycleClassWeight profile : Int) * numericCycleSelectionBinomial profile vector =
      (Binomial (numericCycleProfileWeight profile) (numericCycleProfileWeight (numericCycleSelectedProfile profile vector)) *
        (arithmeticCycleClassWeight (numericCycleSelectedProfile profile vector) *
          arithmeticCycleClassWeight (numericCycleRemainderProfile profile vector)) : Nat) := by
  let vertices := numericCycleProfileVertexListing profile
  let left := numericCycleSelectedProfile profile vector
  let right := numericCycleRemainderProfile profile vector
  let labels := endpointCycleSelectionClassCutLabels vertices profile vector
  have classCount := endpoint_cycle_selection_whole_class_factor vertices profile vector (numeric_cycle_profile_vertex_weight profile)
  have counted := cardinality_bijection ⟨endpointCycleSelectionClassListing vertices profile vector⟩
    ⟨ggfSizedCutProfilePermutationListing vertices left right⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have size : vertices.elements.length = numericCycleProfileWeight left + numericCycleProfileWeight right :=
    (numeric_cycle_profile_vertex_weight profile).trans (numeric_selection_profile_weight_split profile vector).symm
  have cuts := (cardinality_from_listing ⟨ggfSizedCutProfilePermutationListing vertices left right⟩ (ggfSizedCutProfilePermutationListing vertices left right)).trans
    (ggf_sized_cut_profile_binomial_factor vertices left right size)
  exact classCount.symm.trans ((congrArg (fun n : Nat => (n : Int)) counted).trans
    ((congrArg (fun n : Nat => (n : Int)) cuts).trans
      (congrArg (fun n : Nat => ((Binomial n (numericCycleProfileWeight left) *
        (arithmeticCycleClassWeight left * arithmeticCycleClassWeight right) : Nat) : Int)) (numeric_cycle_profile_vertex_weight profile))))

end ReducibleFlow.Formal

