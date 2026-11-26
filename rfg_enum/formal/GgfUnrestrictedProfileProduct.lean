module
public import GgfCutProfileWeights
public import UnrestrictedGraphCycleIndex

@[expose] public section

/-! The actual whole unrestricted graph/permutation/subset population
at each pair of source profiles. Its native coefficient is exactly the
_mul_ggf binomial times two graph-CI cells times one cross factor. -/
namespace ReducibleFlow.Formal

variable {V : Type}

noncomputable def ggfNumericProfileAtlas (vertices : FiniteListing V) (permutation : LabelIso V V)
    (profile : NumericCycleProfile) (inventory : PermutationOrbitInventory vertices permutation = profile.multiplicity) :
    PermutationCycleAtlas permutation (numericCycleProfileIndexLength profile) (numeric_cycle_profile_index_positive profile) :=
  let target := numericCycleProfileVertexListing profile
  let canonical := numericCycleProfilePermutation profile
  let compatible := inventory.trans (numeric_cycle_profile_permutation_inventory profile).symm
  { labels := actualCycleInventoryConjugacy vertices target permutation canonical compatible
    commutes := actual_cycle_inventory_conjugacy_commutes vertices target permutation canonical compatible }

def ggfUnrestrictedProfileFixedNative (leftLoops rightLoops : Bool) (left right : NumericCycleProfile) : Nat :=
  2 ^ unrestrictedGraphSourceExponent leftLoops (unrestrictedCycleProfileWord left) *
    2 ^ unrestrictedGraphSourceExponent rightLoops (unrestrictedCycleProfileWord right) *
    2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right)

theorem ggf_unrestricted_profile_fixed_count (vertices : FiniteListing V) (selected : V → Prop)
    (leftLoops rightLoops : Bool) (left right : NumericCycleProfile)
    (permutation : GgfCutProfilePermutation vertices selected left right) :
    (rootedGraphInvariantListing vertices
      (GgfCutFamily selected (fun E => if leftLoops then True else Loopless E)
        (fun E => if rightLoops then True else Loopless E)) permutation.val.val).elements.length =
      ggfUnrestrictedProfileFixedNative leftLoops rightLoops left right := by
  let mark := ggfCutPermutationSelected permutation.val
  let leftAtlas := ggfNumericProfileAtlas (subtypeListing vertices selected)
    (ggfCutPermutationSplit permutation.val).fst left permutation.property.1
  let rightAtlas := ggfNumericProfileAtlas (subtypeListing vertices (fun v => ¬ selected v))
    (ggfCutPermutationSplit permutation.val).snd right permutation.property.2
  have factor := ggf_invariant_cut_native_cross_factor vertices permutation.val.val mark
    (fun E => if leftLoops then True else Loopless E) (fun E => if rightLoops then True else Loopless E)
    (numericCycleProfileIndexListing left) (numericCycleProfileIndexListing right)
    (numericCycleProfileIndexLength left) (numeric_cycle_profile_index_positive left)
    (numericCycleProfileIndexLength right) (numeric_cycle_profile_index_positive right) leftAtlas rightAtlas
  have first := unrestricted_graph_fixed_native_exponent (subtypeListing vertices selected) leftLoops
    (ggfCutPermutationSplit permutation.val).fst (numericCycleProfileIndexListing left)
    (numericCycleProfileIndexLength left) (numeric_cycle_profile_index_positive left) leftAtlas
  have last := unrestricted_graph_fixed_native_exponent (subtypeListing vertices (fun v => ¬ selected v)) rightLoops
    (ggfCutPermutationSplit permutation.val).snd (numericCycleProfileIndexListing right)
    (numericCycleProfileIndexLength right) (numeric_cycle_profile_index_positive right) rightAtlas
  change (rootedGraphInvariantListing vertices
    (GgfCutFamily selected (fun E => if leftLoops then True else Loopless E)
      (fun E => if rightLoops then True else Loopless E)) permutation.val.val).elements.length =
    (rootedGraphInvariantListing (subtypeListing vertices selected) (fun E => if leftLoops then True else Loopless E)
      (ggfCutPermutationSplit permutation.val).fst).elements.length *
    (rootedGraphInvariantListing (subtypeListing vertices (fun v => ¬ selected v))
      (fun E => if rightLoops then True else Loopless E) (ggfCutPermutationSplit permutation.val).snd).elements.length *
    2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right) at factor
  rw [first, last] at factor
  exact factor.trans (by
    unfold ggfUnrestrictedProfileFixedNative
    rw [unrestricted_graph_source_exponent_model, unrestricted_graph_source_exponent_model]
    rfl)

noncomputable def ggfUnrestrictedProfileProductListing (vertices : FiniteListing V)
    (leftLoops rightLoops : Bool) (left right : NumericCycleProfile) :=
  sigmaListing (ggfSizedCutProfilePermutationListing vertices left right) (fun data =>
    rootedGraphInvariantListing vertices
      (GgfCutFamily data.fst.val (fun E => if leftLoops then True else Loopless E)
        (fun E => if rightLoops then True else Loopless E)) data.snd.val.val)

def ggfUnrestrictedProfileProductNative (n : Nat) (leftLoops rightLoops : Bool) (left right : NumericCycleProfile) : Nat :=
  Binomial n (numericCycleProfileWeight left) *
    unrestrictedGraphCICell leftLoops left * unrestrictedGraphCICell rightLoops right *
      2 ^ unrestrictedCycleCross (unrestrictedCycleProfileWord left) (unrestrictedCycleProfileWord right)

theorem ggf_unrestricted_profile_whole_product (vertices : FiniteListing V)
    (leftLoops rightLoops : Bool) (left right : NumericCycleProfile)
    (size : vertices.elements.length = numericCycleProfileWeight left + numericCycleProfileWeight right) :
    (ggfUnrestrictedProfileProductListing vertices leftLoops rightLoops left right).elements.length =
      ggfUnrestrictedProfileProductNative vertices.elements.length leftLoops rightLoops left right := by
  change (listSigma _ _).length = _
  rw [listSigma_length]
  have values : ((ggfSizedCutProfilePermutationListing vertices left right).elements.map (fun data =>
      (rootedGraphInvariantListing vertices
        (GgfCutFamily data.fst.val (fun E => if leftLoops then True else Loopless E)
          (fun E => if rightLoops then True else Loopless E)) data.snd.val.val).elements.length)) =
      (ggfSizedCutProfilePermutationListing vertices left right).elements.map
        (fun _ => ggfUnrestrictedProfileFixedNative leftLoops rightLoops left right) := by
    apply List.map_congr_left
    intro data _
    exact ggf_unrestricted_profile_fixed_count vertices data.fst.val leftLoops rightLoops left right data.snd
  rw [values, sum_map_constant, ggf_sized_cut_profile_binomial_factor vertices left right size]
  unfold ggfUnrestrictedProfileFixedNative ggfUnrestrictedProfileProductNative unrestrictedGraphCICell
  simp only [Nat.mul_assoc, Nat.mul_left_comm]

end ReducibleFlow.Formal

