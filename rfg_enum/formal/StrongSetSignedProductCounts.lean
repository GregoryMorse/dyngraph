module
public import StrongSetSignedProductBijection

@[expose] public section

/-! Whole signed Strong SET product count, derived from the actual graph-cut
bijection and full SCC-orbit cancellation. No Euler or inverse assumption. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def strongSetSourceCutWeight (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool)
    (data : StrongSetSourceCutPopulation permutation loops) : Int :=
  AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices data.snd.val.val)
    (invariantSubsetPermutation permutation data.snd.val) (inducedRelation data.fst.val.val data.snd.val.val)
    (sccSourceInducedInvariant data.fst.property data.snd.val))

noncomputable def strongSetSplitWeight (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool)
    (data : StrongSetSplitPopulation permutation loops) : Int :=
  AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices data.fst.val)
    (invariantSubsetPermutation permutation data.fst) data.snd.fst.val.val data.snd.fst.property)

theorem strong_set_empty_positive_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool)
    (empty : vertices.elements.length = 0) :
    (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation).elements.length = 1 := by
  have absent : ∀ v : V, False := by
    intro v
    have member := vertices.complete v
    rw [List.length_eq_zero_iff.mp empty] at member
    cases member
  let graph : StrongSetFixedGraph permutation loops :=
    ⟨⟨fun _ _ => False, ⟨by cases loops <;> simp [sccSourceLoopFamily, Loopless],
      fun _ _ edge => False.elim edge⟩⟩, fun _ _ => Iff.rfl⟩
  let labels : LabelIso (StrongSetFixedGraph permutation loops) Unit := {
    forward := fun _ => ()
    backward := fun _ => graph
    left_inverse := fun _ => Subtype.ext (Subtype.ext (funext (fun a => False.elim (absent a))))
    right_inverse := fun _ => rfl }
  exact bijection_listing_length _ unitListing labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem strong_set_source_cut_whole_signed_unit (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    ((strongSetSourceCutPopulationListing vertices permutation loops).elements.map
      (strongSetSourceCutWeight vertices permutation loops)).sum = if vertices.elements.length = 0 then 1 else 0 := by
  classical
  unfold strongSetSourceCutPopulationListing
  rw [weighted_sigma_sum_integer]
  have rows := congrArg List.sum (List.map_congr_left
    (l := (rootedGraphInvariantListing vertices (sccSourceDiscreteFamily loops) permutation).elements)
    (fun graph _ => scc_source_cut_whole_internal_sign_unit vertices permutation graph.val.val graph.property))
  refine rows.trans ?_
  by_cases empty : vertices.elements.length = 0
  · simp only [ite_eq_left empty]
    rw [finite_listing_ones_integer, cardinality_from_listing _ _, strong_set_empty_positive_count vertices permutation loops empty]
    rfl
  · simp only [ite_eq_right empty]
    exact sum_map_zero_integer _

theorem strong_set_split_whole_signed_unit (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    ((strongSetSplitPopulationListing vertices permutation loops).elements.map
      (strongSetSplitWeight vertices permutation loops)).sum = if vertices.elements.length = 0 then 1 else 0 :=
  (weighted_sum_relabel_integer (strongSetSourceCutPopulationListing vertices permutation loops)
    (strongSetSplitPopulationListing vertices permutation loops) (strongSetSourceCutLabels permutation loops)
    (strongSetSourceCutWeight vertices permutation loops) (strongSetSplitWeight vertices permutation loops) (fun _ => rfl)).symm.trans
      (strong_set_source_cut_whole_signed_unit vertices permutation loops)

theorem strong_set_whole_signed_positive_product (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) loops *
        (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ : Int))).sum =
      if vertices.elements.length = 0 then 1 else 0 := by
  have expanded := weighted_sigma_sum_integer (invariantPredicateListing vertices permutation)
    (fun selected => productListing
      (rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation selected))
      (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))))
    (strongSetSplitWeight vertices permutation loops)
  have rows : ∀ selected : InvariantPredicate permutation,
      ((productListing
        (rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
          (invariantSubsetPermutation permutation selected))
        (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceDiscreteFamily loops)
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))).elements.map
        (fun pair => strongSetSplitWeight vertices permutation loops ⟨selected, pair⟩)).sum =
        sccSourceDiscreteSignedCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) loops *
        (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ : Int) := by
    intro selected
    have product := weighted_product_sum_integer
      (rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation selected))
      (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
      (fun pair => strongSetSplitWeight vertices permutation loops ⟨selected, pair⟩)
    refine product.trans ?_
    unfold strongSetSplitWeight
    have inner := congrArg List.sum (List.map_congr_left
      (l := (rootedGraphInvariantListing (subtypeListing vertices selected.val) (sccSourceDiscreteFamily loops)
        (invariantSubsetPermutation permutation selected)).elements)
      (fun graph _ => finite_listing_constant_integer
        (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v)) (sccSourceDiscreteFamily loops)
          (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)))
        (AlternatingSign (sccSourceGraphOrbitCount (subtypeListing vertices selected.val)
          (invariantSubsetPermutation permutation selected) graph.val.val graph.property))))
    refine inner.trans ?_
    exact sum_map_mul_right_integer _ _ _
  exact (congrArg List.sum (List.map_congr_left (fun selected _ => rows selected))).symm.trans
    (expanded.symm.trans (strong_set_split_whole_signed_unit vertices permutation loops))

theorem endpoint_positive_set_content_inventory_invariant (loops : Bool) (first second : NumericCycleProfile)
    (same : first.multiplicity = second.multiplicity) : endpointPositiveSetContent loops first = endpointPositiveSetContent loops second :=
  congrArg (fun n : Nat => (n : Int))
    (endpoint_positive_strong_set_profile_count (numericCycleProfileVertexListing first) (numericCycleProfilePermutation first)
      loops second ((numeric_cycle_profile_permutation_inventory first).trans same))

theorem endpoint_signed_positive_actual_subset_weight (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (selected : InvariantPredicate permutation) :
    sccSourceDiscreteSignedCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) loops *
      (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
        (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ : Int) =
      endpointSignedSetContent loops (actualMarkedNumericProfile vertices permutation selected) *
        endpointPositiveSetContent loops (actualUnmarkedNumericProfile vertices permutation selected) := by
  have source := scc_source_profile_fixed_signed_count (subtypeListing vertices selected.val)
    (invariantSubsetPermutation permutation selected) loops (actualMarkedNumericProfile vertices permutation selected) rfl
  have rest := endpoint_positive_strong_set_profile_count (subtypeListing vertices (fun v => ¬ selected.val v))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected)) loops
    (actualUnmarkedNumericProfile vertices permutation selected) rfl
  unfold endpointSignedSetContent endpointPositiveSetContent
  exact (congrArg (fun n : Int => n *
    (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
      (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ : Int)) source).trans
      (congrArg (fun n : Nat => sccSourceProfileFixedSigned loops (actualMarkedNumericProfile vertices permutation selected) * (n : Int)) rest)

theorem endpoint_ci_signed_positive_whole_inverse (loops : Bool) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (endpointSignedSetContent loops) (endpointPositiveSetContent loops) profile =
      if numericCycleProfileWeight profile = 0 then 1 else 0 := by
  let vertices := numericCycleProfileVertexListing profile
  let permutation := numericCycleProfilePermutation profile
  have original := strong_set_whole_signed_positive_product vertices permutation loops
  have profileRows : ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
      sccSourceDiscreteSignedCount (subtypeListing vertices selected.val) (invariantSubsetPermutation permutation selected) loops *
        (finiteCardinality ⟨rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected.val v))
          (sccSourceDiscreteFamily loops) (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))⟩ : Int))).sum =
      ((invariantPredicateListing vertices permutation).elements.map (fun selected =>
        endpointSignedSetContent loops (actualMarkedNumericProfile vertices permutation selected) *
          endpointPositiveSetContent loops (actualUnmarkedNumericProfile vertices permutation selected))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    exact endpoint_signed_positive_actual_subset_weight vertices permutation loops selected
  have grouped := endpoint_actual_selection_profile_sum vertices permutation
    (fun a b => endpointSignedSetContent loops a * endpointPositiveSetContent loops b) (by
      intro a b c d ac bd
      rw [endpoint_signed_set_content_inventory_invariant loops a b ac,
        endpoint_positive_set_content_inventory_invariant loops c d bd])
  have canonical : (actualPermutationNumericProfile vertices permutation).multiplicity = profile.multiplicity :=
    numeric_cycle_profile_permutation_inventory profile
  have rebased := endpoint_ci_profile_product_inventory_invariant (endpointSignedSetContent loops) (endpointPositiveSetContent loops)
    (endpoint_signed_set_content_inventory_invariant loops) (endpoint_positive_set_content_inventory_invariant loops)
    (actualPermutationNumericProfile vertices permutation) profile canonical
  exact rebased.symm.trans (grouped.symm.trans (profileRows.symm.trans
    (original.trans (congrArg (fun n => if n = 0 then (1 : Int) else 0) (numeric_cycle_profile_vertex_weight profile)))))

theorem endpoint_ci_profile_product_commutative (left right : NumericCycleProfile → Int)
    (leftInvariant : ∀ a b, a.multiplicity = b.multiplicity → left a = left b)
    (rightInvariant : ∀ a b, a.multiplicity = b.multiplicity → right a = right b)
    (profile : NumericCycleProfile) : endpointCiProfileProduct left right profile = endpointCiProfileProduct right left profile := by
  unfold endpointCiProfileProduct endpointProfileSelectionSum
  apply weighted_sum_relabel_integer _ _ (numericCycleComplementVectorLabels profile)
  intro vector
  have first := leftInvariant (numericCycleSelectedProfile profile vector)
    (numericCycleRemainderProfile profile (numericCycleComplementVector profile vector))
    (numeric_cycle_complement_remainder_profile profile vector).symm
  have second := rightInvariant (numericCycleRemainderProfile profile vector)
    (numericCycleSelectedProfile profile (numericCycleComplementVector profile vector))
    (numeric_cycle_complement_selected_profile profile vector).symm
  change numericCycleSelectionBinomial profile vector *
    (left (numericCycleSelectedProfile profile vector) * right (numericCycleRemainderProfile profile vector)) =
    numericCycleSelectionBinomial profile (numericCycleComplementVector profile vector) *
      (right (numericCycleSelectedProfile profile (numericCycleComplementVector profile vector)) *
        left (numericCycleRemainderProfile profile (numericCycleComplementVector profile vector)))
  rw [numeric_cycle_complement_binomial, first, second, Int.mul_comm (left _)]

theorem endpoint_ci_positive_signed_whole_inverse (loops : Bool) (profile : NumericCycleProfile) :
    endpointCiProfileProduct (endpointPositiveSetContent loops) (endpointSignedSetContent loops) profile =
      if numericCycleProfileWeight profile = 0 then 1 else 0 :=
  (endpoint_ci_profile_product_commutative _ _ (endpoint_positive_set_content_inventory_invariant loops)
    (endpoint_signed_set_content_inventory_invariant loops) profile).trans
      (endpoint_ci_signed_positive_whole_inverse loops profile)

theorem endpoint_ci_positive_signed_native_unit (loops : Bool) (leftBound rightBound size : Nat)
    (bounded : size < min leftBound rightBound) (output : CyclePartition size) :
    ggfDictionaryLookup ((ciSourceMultiply (ggfProfileLevels (endpointClassProfileSeries (endpointPositiveSetContent loops)) leftBound)
      (ggfProfileLevels (endpointClassProfileSeries (endpointSignedSetContent loops)) rightBound)).getD size [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile size output)) = if size = 0 then 1 else 0 := by
  classical
  have model := endpoint_ci_native_whole_selection_model (endpointPositiveSetContent loops) (endpointSignedSetContent loops)
    (by
      intro a b c d ac bd
      rw [endpoint_positive_set_content_inventory_invariant loops a c ac,
        endpoint_signed_set_content_inventory_invariant loops b d bd]) leftBound rightBound size bounded output
  change _ = (arithmeticCycleClassWeight (cyclePartitionNumericProfile size output) : Int) *
    endpointCiProfileProduct (endpointPositiveSetContent loops) (endpointSignedSetContent loops) (cyclePartitionNumericProfile size output) at model
  rw [endpoint_ci_positive_signed_whole_inverse, cycle_partition_numeric_profile_weight] at model
  refine model.trans ?_
  by_cases empty : size = 0
  · subst size
    rw [ite_eq_left rfl, ggf_actual_empty_profile_class, Int.natCast_one, Int.one_mul]
  · rw [ite_eq_right empty, Int.mul_zero]

end ReducibleFlow.Formal

