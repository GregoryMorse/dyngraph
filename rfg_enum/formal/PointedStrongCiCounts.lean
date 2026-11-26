module
public import CiSourcePointing
public import SigmaCounting

@[expose] public section

/-! WHOLE Strong graphs with one fixed entry or ordered DISTINCT fixed
endpoints. Genuine Point(S)/DPt(S) native queries cover full permutations,
both loop flags and every positive order. No header restriction on atoms. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev PointedStrongFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  StrongSetInvariantAtom permutation loops × PermutationFixedPoint permutation

abbrev DistinctPermutationFixedPair (permutation : LabelIso V V) :=
  (first : PermutationFixedPoint permutation) × {second : PermutationFixedPoint permutation // second ≠ first}

abbrev DoublePointedStrongFixedGraph (permutation : LabelIso V V) (loops : Bool) :=
  StrongSetInvariantAtom permutation loops × DistinctPermutationFixedPair permutation

noncomputable def distinctPermutationFixedPairListing (vertices : FiniteListing V) (permutation : LabelIso V V) :
    FiniteListing (DistinctPermutationFixedPair permutation) :=
  sigmaListing (permutationFixedPointListing vertices permutation)
    (fun first => allowedLoopListing (permutationFixedPointListing vertices permutation) (fun second => second = first))

noncomputable def pointedStrongFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) : FiniteListing (PointedStrongFixedGraph permutation loops) :=
  productListing (strongSetInvariantAtomListing vertices permutation loops) (permutationFixedPointListing vertices permutation)

noncomputable def doublePointedStrongFixedGraphListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) : FiniteListing (DoublePointedStrongFixedGraph permutation loops) :=
  productListing (strongSetInvariantAtomListing vertices permutation loops) (distinctPermutationFixedPairListing vertices permutation)

theorem distinct_permutation_fixed_pair_whole_count (vertices : FiniteListing V) (permutation : LabelIso V V) :
    finiteCardinality ⟨distinctPermutationFixedPairListing vertices permutation⟩ =
      PermutationOrbitInventory vertices permutation 1 * (PermutationOrbitInventory vertices permutation 1 - 1) := by
  rw [cardinality_sigma (permutationFixedPointListing vertices permutation)
    (fun first => ⟨allowedLoopListing (permutationFixedPointListing vertices permutation) (fun second => second = first)⟩)]
  have fibers :
      ((permutationFixedPointListing vertices permutation).elements.map (fun first =>
        finiteCardinality ⟨allowedLoopListing (permutationFixedPointListing vertices permutation) (fun second => second = first)⟩)).sum =
      ((permutationFixedPointListing vertices permutation).elements.map (fun _ =>
        (permutationFixedPointListing vertices permutation).elements.length - 1)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro first _
    rw [cardinality_from_listing _ (allowedLoopListing (permutationFixedPointListing vertices permutation) (fun second => second = first)),
      allowed_one_length]
  rw [fibers, sum_map_constant, permutation_fixed_point_inventory]

theorem pointed_strong_fixed_graph_whole_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation loops⟩ =
      finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ * PermutationOrbitInventory vertices permutation 1 := by
  rw [cardinality_product ⟨strongSetInvariantAtomListing vertices permutation loops⟩
    ⟨permutationFixedPointListing vertices permutation⟩,
    cardinality_from_listing _ (permutationFixedPointListing vertices permutation), permutation_fixed_point_inventory]

theorem double_pointed_strong_fixed_graph_whole_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    finiteCardinality ⟨doublePointedStrongFixedGraphListing vertices permutation loops⟩ =
      finiteCardinality ⟨strongSetInvariantAtomListing vertices permutation loops⟩ * PermutationOrbitInventory vertices permutation 1 *
        (PermutationOrbitInventory vertices permutation 1 - 1) := by
  rw [cardinality_product ⟨strongSetInvariantAtomListing vertices permutation loops⟩
    ⟨distinctPermutationFixedPairListing vertices permutation⟩, distinct_permutation_fixed_pair_whole_count, Nat.mul_assoc]

def pointedStrongCiSource (loops : Bool) (bound : Nat) : List GgfWordTable := pointCiSource (strongCiSource loops bound)

def doublePointedStrongCiSource (loops : Bool) (bound : Nat) : List GgfWordTable := doublePointCiSource (strongCiSource loops bound)

theorem pointed_strong_ci_source_actual_profile_getter (loops : Bool) (bound row : Nat) (positive : 0 < row)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    ggfDictionaryLookup ((pointedStrongCiSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile row output) *
        actualStrongProfileCount loops (cyclePartitionNumericProfile row output) * output.val 1 : Nat) := by
  rw [pointedStrongCiSource, point_ci_source_whole_getter _ _ _ (strong_ci_source_output_unique loops bound row bounded),
    strong_ci_source_actual_profile_getter loops bound row positive bounded output, unrestricted_profile_word_multiplicity]
  rfl

theorem double_pointed_strong_ci_source_actual_profile_getter (loops : Bool) (bound row : Nat) (positive : 0 < row)
    (bounded : row < bound + 1) (output : CyclePartition row) :
    ggfDictionaryLookup ((doublePointedStrongCiSource loops bound).getD row [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile row output)) =
      (arithmeticCycleClassWeight (cyclePartitionNumericProfile row output) *
        actualStrongProfileCount loops (cyclePartitionNumericProfile row output) * output.val 1 * (output.val 1 - 1) : Nat) := by
  rw [doublePointedStrongCiSource, double_point_ci_source_whole_getter _ _ _ (strong_ci_source_output_unique loops bound row bounded),
    strong_ci_source_actual_profile_getter loops bound row positive bounded output, unrestricted_profile_word_multiplicity]
  rfl

theorem pointed_strong_ci_source_whole_literal_graph_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (bound : Nat) (positive : 0 < vertices.elements.length) (bounded : vertices.elements.length < bound + 1)
    (output : CyclePartition vertices.elements.length) (inventory : PermutationOrbitInventory vertices permutation = output.val) :
    (ggfDictionaryLookup ((pointedStrongCiSource loops bound).getD vertices.elements.length [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output))).toNat =
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length output) *
        finiteCardinality ⟨pointedStrongFixedGraphListing vertices permutation loops⟩ := by
  rw [pointed_strong_ci_source_actual_profile_getter loops bound vertices.elements.length positive bounded output,
    Int.toNat_natCast, pointed_strong_fixed_graph_whole_count, inventory,
    actual_strong_profile_count_model vertices permutation loops (cyclePartitionNumericProfile vertices.elements.length output) inventory,
    Nat.mul_assoc]

theorem double_pointed_strong_ci_source_whole_literal_graph_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (loops : Bool) (bound : Nat) (positive : 0 < vertices.elements.length) (bounded : vertices.elements.length < bound + 1)
    (output : CyclePartition vertices.elements.length) (inventory : PermutationOrbitInventory vertices permutation = output.val) :
    (ggfDictionaryLookup ((doublePointedStrongCiSource loops bound).getD vertices.elements.length [])
      (unrestrictedCycleProfileWord (cyclePartitionNumericProfile vertices.elements.length output))).toNat =
      arithmeticCycleClassWeight (cyclePartitionNumericProfile vertices.elements.length output) *
        finiteCardinality ⟨doublePointedStrongFixedGraphListing vertices permutation loops⟩ := by
  rw [double_pointed_strong_ci_source_actual_profile_getter loops bound vertices.elements.length positive bounded output,
    Int.toNat_natCast, double_pointed_strong_fixed_graph_whole_count, inventory,
    actual_strong_profile_count_model vertices permutation loops (cyclePartitionNumericProfile vertices.elements.length output) inventory]
  simp only [Nat.mul_assoc]

end ReducibleFlow.Formal

