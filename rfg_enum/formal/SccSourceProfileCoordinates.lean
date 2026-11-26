module
public import SccSignedProfileProducts

@[expose] public section

/-! Literal complete profile coordinates for every full permutation and
every invariant vertex subset. Fibers are exactly the previously counted
whole subset/permutation populations, with both inverse maps. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev SccSourcePermutationCut (V : Type u) := Sigma (fun permutation : LabelIso V V => InvariantPredicate permutation)
abbrev SccSourceSplitProfile (n : Nat) := Sigma (fun i : Fin (n + 1) => CyclePartition (n - i.val) × CyclePartition i.val)

def sccSourceReindexPartition {n m : Nat} (same : n = m) (partition : CyclePartition n) : CyclePartition m :=
  ⟨partition.val, by cases same; exact partition.property⟩

noncomputable def sccSourceSplitProfileTag (vertices : FiniteListing V) (data : SccSourcePermutationCut V) :
    SccSourceSplitProfile vertices.elements.length := by
  let left := subtypeListing vertices data.snd.val
  let right := subtypeListing vertices (fun v => ¬ data.snd.val v)
  have total := subset_and_complement_size vertices data.snd.val
  change left.elements.length + right.elements.length = vertices.elements.length at total
  have within : left.elements.length < vertices.elements.length + 1 := by omega
  have complement : right.elements.length = vertices.elements.length - left.elements.length := by omega
  exact ⟨⟨left.elements.length, within⟩,
    sccSourceReindexPartition complement (actualCyclePartition right
      (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd))),
    actualCyclePartition left (invariantSubsetPermutation data.fst data.snd)⟩

theorem scc_source_split_profile_tag_iff (vertices : FiniteListing V) (data : SccSourcePermutationCut V)
    (profile : SccSourceSplitProfile vertices.elements.length) :
    sccSourceSplitProfileTag vertices data = profile ↔
      selectionSize vertices.elements data.snd.val = profile.fst.val ∧
      PermutationOrbitInventory (subtypeListing vertices data.snd.val)
        (invariantSubsetPermutation data.fst data.snd) = profile.snd.snd.val ∧
      PermutationOrbitInventory (subtypeListing vertices (fun v => ¬ data.snd.val v))
        (invariantSubsetPermutation data.fst (complementInvariantPredicate data.fst data.snd)) = profile.snd.fst.val := by
  constructor
  · intro same
    subst profile
    exact ⟨(selection_size_listing vertices data.snd.val).symm, rfl, rfl⟩
  · intro ⟨size, left, right⟩
    obtain ⟨i, last, first⟩ := profile
    have sameIndex : i = (sccSourceSplitProfileTag vertices data).fst :=
      Fin.ext (size.symm.trans (selection_size_listing vertices data.snd.val).symm)
    subst i
    apply congrArg (Sigma.mk (sccSourceSplitProfileTag vertices data).fst)
    exact Prod.ext (Subtype.ext right) (Subtype.ext left)

noncomputable def sccSourceSplitProfileFiberLabels (vertices : FiniteListing V)
    (profile : SccSourceSplitProfile vertices.elements.length) :
    LabelIso (TagFiber (sccSourceSplitProfileTag vertices) profile)
      (Sigma (fun selected : {selected : V → Prop // selectionSize vertices.elements selected = profile.fst.val} =>
        GgfCutProfilePermutation vertices selected.val
          (cyclePartitionNumericProfile profile.fst.val profile.snd.snd)
          (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst))) where
  forward source := by
    have exactProfile := (scc_source_split_profile_tag_iff vertices source.val profile).mp source.property
    exact ⟨⟨source.val.snd.val, exactProfile.1⟩,
      ⟨⟨source.val.fst, source.val.snd.property⟩, exactProfile.2.1, exactProfile.2.2⟩⟩
  backward target := by
    let data : SccSourcePermutationCut V := ⟨target.snd.val.val, ggfCutPermutationSelected target.snd.val⟩
    exact ⟨data, (scc_source_split_profile_tag_iff vertices data profile).mpr
      ⟨target.fst.property, target.snd.property.1, target.snd.property.2⟩⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := rfl

noncomputable def sccSourcePermutationCutListing (vertices : FiniteListing V) :
    FiniteListing (SccSourcePermutationCut V) :=
  sigmaListing (labelIsoListing vertices) (fun permutation => invariantPredicateListing vertices permutation)

noncomputable def sccSourceSplitProfileListing (n : Nat) : FiniteListing (SccSourceSplitProfile n) :=
  sigmaListing (finListing (n + 1)) (fun i =>
    productListing (oeisArithmeticCyclePartitionListing (n - i.val)) (oeisArithmeticCyclePartitionListing i.val))

theorem scc_source_split_profile_whole_fiber_count (vertices : FiniteListing V)
    (profile : SccSourceSplitProfile vertices.elements.length) :
    (tagFiberListing (sccSourcePermutationCutListing vertices) (sccSourceSplitProfileTag vertices) profile).elements.length =
      Binomial vertices.elements.length profile.fst.val *
        (arithmeticCycleClassWeight (cyclePartitionNumericProfile profile.fst.val profile.snd.snd) *
          arithmeticCycleClassWeight (cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst)) := by
  let left := cyclePartitionNumericProfile profile.fst.val profile.snd.snd
  let right := cyclePartitionNumericProfile (vertices.elements.length - profile.fst.val) profile.snd.fst
  have size : vertices.elements.length = numericCycleProfileWeight left + numericCycleProfileWeight right := by
    rw [cycle_partition_numeric_profile_weight, cycle_partition_numeric_profile_weight]
    have within := profile.fst.isLt
    omega
  let labels := sccSourceSplitProfileFiberLabels vertices profile
  let target := sigmaListing (subsetSizeListing vertices profile.fst.val) (fun selected =>
    ggfCutProfilePermutationListing vertices selected.val left right)
  have same := bijection_listing_length
    (tagFiberListing (sccSourcePermutationCutListing vertices) (sccSourceSplitProfileTag vertices) profile)
    target labels.forward labels.backward labels.left_inverse labels.right_inverse
  have targetCount : target.elements.length =
      (ggfSizedCutProfilePermutationListing vertices left right).elements.length := by
    unfold target ggfSizedCutProfilePermutationListing
    rw [cycle_partition_numeric_profile_weight]
  exact same.trans (targetCount.trans (by
    rw [ggf_sized_cut_profile_binomial_factor vertices left right size, cycle_partition_numeric_profile_weight]))


theorem scc_source_split_profile_whole_inventory (vertices : FiniteListing V)
    (data : SccSourcePermutationCut V) :
    (numericCycleProfileSum
      (cyclePartitionNumericProfile (sccSourceSplitProfileTag vertices data).fst.val
        (sccSourceSplitProfileTag vertices data).snd.snd)
      (cyclePartitionNumericProfile (vertices.elements.length - (sccSourceSplitProfileTag vertices data).fst.val)
        (sccSourceSplitProfileTag vertices data).snd.fst)).multiplicity =
      PermutationOrbitInventory vertices data.fst := by
  funext length
  exact (invariant_selection_cycle_inventory_split vertices data.fst data.snd length).symm

end ReducibleFlow.Formal

