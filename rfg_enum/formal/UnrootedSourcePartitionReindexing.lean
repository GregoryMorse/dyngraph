module
public import UnrootedSaturatedPartitionSplit
public import SignedColoredAcyclicSourceSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev UnrootedMarkedPartition (V : Type u) := Sigma (fun partition : Setoid V => Quotient partition → Prop)

abbrev UnrootedSaturatedMarkedPartition (V : Type u) :=
  Sigma (fun selected : V → Prop => {partition : Setoid V // PartitionSaturated partition selected})

def unrootedBlockMarksToSupport (data : UnrootedMarkedPartition V) : UnrootedSaturatedMarkedPartition V :=
  ⟨(fun v => data.snd (Quotient.mk data.fst v)), ⟨data.fst,
    fun _ _ related => Iff.of_eq (congrArg data.snd (Quotient.sound related))⟩⟩

def unrootedSupportToBlockMarks (data : UnrootedSaturatedMarkedPartition V) : UnrootedMarkedPartition V :=
  ⟨data.snd.val, Quotient.lift data.fst (fun a b related => propext (data.snd.property a b related))⟩

theorem unrooted_block_support_roundtrip (data : UnrootedMarkedPartition V) :
    unrootedSupportToBlockMarks (unrootedBlockMarksToSupport data) = data := by
  apply Sigma.ext
  · rfl
  · apply heq_of_eq
    funext block
    induction block using Quotient.inductionOn with
    | h v => rfl

theorem unrooted_support_block_roundtrip (data : UnrootedSaturatedMarkedPartition V) :
    unrootedBlockMarksToSupport (unrootedSupportToBlockMarks data) = data := by
  rcases data with ⟨selected, partition, saturated⟩
  rfl

def unrootedBlockSupportLabels (V : Type u) :
    LabelIso (UnrootedMarkedPartition V) (UnrootedSaturatedMarkedPartition V) where
  forward := unrootedBlockMarksToSupport
  backward := unrootedSupportToBlockMarks
  left_inverse := unrooted_block_support_roundtrip
  right_inverse := unrooted_support_block_roundtrip

abbrev UnrootedSourceSplitRows (V : Type u) :=
  Sigma (fun selected : V → Prop => Setoid {v // selected v} × Setoid {v // ¬ selected v})

def splitUnrootedSaturatedSourcePartition (data : UnrootedSaturatedMarkedPartition V) :
    UnrootedSourceSplitRows V :=
  ⟨data.fst, restrictSetPartition data.snd.val data.fst, restrictSetPartition data.snd.val (fun v => ¬ data.fst v)⟩

noncomputable def joinUnrootedSaturatedSourcePartition (data : UnrootedSourceSplitRows V) :
    UnrootedSaturatedMarkedPartition V :=
  ⟨data.fst, ⟨joinUnrootedSplitPartitions data.fst data.snd.fst data.snd.snd,
    joined_unrooted_partition_saturated data.fst data.snd.fst data.snd.snd⟩⟩

theorem unrooted_saturated_source_join_split (data : UnrootedSaturatedMarkedPartition V) :
    joinUnrootedSaturatedSourcePartition (splitUnrootedSaturatedSourcePartition data) = data := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Subtype.ext (join_restrict_saturated_unrooted_partition data.snd.val data.fst data.snd.property))

theorem unrooted_saturated_source_split_join (data : UnrootedSourceSplitRows V) :
    splitUnrootedSaturatedSourcePartition (joinUnrootedSaturatedSourcePartition data) = data := by
  apply Sigma.ext
  · rfl
  · exact heq_of_eq (Prod.ext (restrict_join_unrooted_left data.fst data.snd.fst data.snd.snd)
      (restrict_join_unrooted_right data.fst data.snd.fst data.snd.snd))

noncomputable def unrootedSourcePartitionSplitLabels (V : Type u) :
    LabelIso (UnrootedMarkedPartition V) (UnrootedSourceSplitRows V) :=
  (unrootedBlockSupportLabels V).trans ⟨splitUnrootedSaturatedSourcePartition, joinUnrootedSaturatedSourcePartition,
    unrooted_saturated_source_join_split, unrooted_saturated_source_split_join⟩

noncomputable def unrootedMarkedPartitionListing (vertices : FiniteListing V) :
    FiniteListing (UnrootedMarkedPartition V) :=
  sigmaListing (unrootedPartitionListing vertices) (fun partition =>
    predicateListing (quotientListing vertices partition).elements (quotientListing vertices partition).complete)

noncomputable def unrootedSourceSplitListing (vertices : FiniteListing V) : FiniteListing (UnrootedSourceSplitRows V) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (fun selected =>
    productListing (unrootedPartitionListing (subtypeListing vertices selected))
      (unrootedPartitionListing (subtypeListing vertices (fun v => ¬ selected v))))

theorem unrooted_marked_source_split_integer_sum (vertices : FiniteListing V)
    (weight : UnrootedMarkedPartition V → Int) :
    ((unrootedMarkedPartitionListing vertices).elements.map weight).sum =
      ((unrootedSourceSplitListing vertices).elements.map (fun data =>
        weight ((unrootedSourcePartitionSplitLabels V).backward data))).sum :=
  weighted_sum_relabel_integer _ _ (unrootedSourcePartitionSplitLabels V) weight
    (fun data => weight ((unrootedSourcePartitionSplitLabels V).backward data))
    (fun data => congrArg weight ((unrootedSourcePartitionSplitLabels V).left_inverse data).symm)

theorem signed_colored_source_inventory_marked_partition_sum (vertices : FiniteListing V)
    (ordinary correction : Nat → Int) (ku km : Nat) (anchor : V) :
    signedColoredAcyclicInventorySum vertices ordinary correction ku km =
      ((unrootedMarkedPartitionListing vertices).elements.map (fun data =>
        signedColoredSourcePartitionTerm vertices ordinary correction ku km data.fst data.snd)).sum := by
  rw [signed_colored_acyclic_inventory_source_sieve vertices ordinary correction ku km anchor,
    unrootedMarkedPartitionListing, weighted_sigma_sum_integer]
  apply congrArg List.sum
  apply List.map_congr_left
  intro partition _
  have elements : (predicateListing (quotientListing vertices partition).elements
      (quotientListing vertices partition).complete).elements =
        predicateCandidates (quotientListing vertices partition).elements :=
    uniqueList_eq_of_nodup (predicateCandidates_nodup (quotientListing vertices partition).nodup)
  rw [elements]

end ReducibleFlow.Formal

