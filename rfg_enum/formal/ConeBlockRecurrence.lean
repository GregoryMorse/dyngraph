module
public import AnchoredSubsetCounting

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def anchoredBlockTag {h a : V} (listing : FiniteListing V) (block : AnchoredBlock V h a) :
    Fin (listing.elements.length - 1) :=
  ⟨(blockListing listing block).elements.length - 1, by
    have positive := anchored_block_size_positive listing block
    have bound := anchored_block_size_bounded listing block
    omega⟩

theorem anchored_block_tag_size {h a : V} (listing : FiniteListing V) (block : AnchoredBlock V h a) :
    (anchoredBlockTag listing block).val + 1 = (blockListing listing block).elements.length := by
  have positive := anchored_block_size_positive listing block
  change (blockListing listing block).elements.length - 1 + 1 = _
  omega

theorem anchored_block_tag_filter_count (listing : FiniteListing V) (h a : V)
    (different : a ≠ h) (i : Fin (listing.elements.length - 1)) :
    ((anchoredBlockListing listing h a).elements.filter
      (fun block => decide (anchoredBlockTag listing block = i))).length =
        Binomial (listing.elements.length - 2) i.val := by
  classical
  have predicates : (fun block : AnchoredBlock V h a => decide (anchoredBlockTag listing block = i)) =
      (fun block => decide ((blockListing listing block).elements.length = i.val + 1)) := by
    funext block
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    have size := anchored_block_tag_size listing block
    constructor
    · intro same
      have values := congrArg Fin.val same
      omega
    · intro same
      apply Fin.ext
      omega
  rw [predicates]
  have count := anchored_subset_size_count listing h a different i.val
  rw [cardinality_from_listing _ (anchoredBlockSizeListing listing h a (i.val + 1)),
    anchoredBlockSizeListing, subtypeListing_length] at count
  exact count

theorem complement_cone_block_count_by_size {h a : V} (listing : FiniteListing V)
    (block : AnchoredBlock V h a) (k : Nat) :
    finiteCardinality ⟨coneLayerBlockListing (complementListing listing block) (complementRoot block) k⟩ =
      ConeBlockNumber (listing.elements.length - 1 - (blockListing listing block).elements.length) k := by
  rw [cone_layer_block_count_by_size]
  have size := anchored_block_complement_size listing block
  exact congrArg (fun size => ConeBlockNumber size k) (by rw [size]; omega)

/-- Cardinality-only anchored convolution. All terms are retained;
terms beyond the admissible block-size bound vanish by the proved
above-size boundary for ConeBlockNumber. -/
theorem cone_layer_anchored_numerical (listing : FiniteListing V) (h a : V)
    (different : a ≠ h) (k : Nat) :
    finiteCardinality ⟨coneLayerBlockListing listing h (k + 1)⟩ =
      ((finListing (listing.elements.length - 1)).elements.map (fun i =>
        Binomial (listing.elements.length - 2) i.val * (i.val + 1) * ConeNumber (i.val + 1) *
          ConeBlockNumber (listing.elements.length - 1 - (i.val + 1)) k)).sum := by
  classical
  rw [cone_layer_anchored_recurrence listing h a different k]
  let weight : Fin (listing.elements.length - 1) → Nat := fun i =>
    (i.val + 1) * ConeNumber (i.val + 1) * ConeBlockNumber (listing.elements.length - 1 - (i.val + 1)) k
  have pointwise : ∀ block : AnchoredBlock V h a,
      (blockListing listing block).elements.length * ConeNumber (blockListing listing block).elements.length *
        finiteCardinality ⟨coneLayerBlockListing (complementListing listing block) (complementRoot block) k⟩ =
      weight (anchoredBlockTag listing block) := by
    intro block
    rw [complement_cone_block_count_by_size]
    unfold weight
    rw [anchored_block_tag_size]
  rw [congrArg List.sum (List.map_congr_left (fun block _ => pointwise block))]
  have grouped := finite_weighted_grouping (anchoredBlockListing listing h a).elements
    (finListing (listing.elements.length - 1)) (anchoredBlockTag listing) weight
  rw [grouped]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [anchored_block_tag_filter_count listing h a different i]
  simp only [weight, Nat.mul_assoc]

/-- The binomial block-table recurrence for actual independent cone
layers on a fixed n+1-label set. The content is m*g(m), and the
remaining set has n+1-m labels excluding the external root. -/
theorem cone_block_number_recurrence (n k : Nat) : ConeBlockNumber (n + 1) (k + 1) =
    ((finListing (n + 1)).elements.map (fun i =>
      Binomial n i.val * (i.val + 1) * ConeNumber (i.val + 1) * ConeBlockNumber (n - i.val) k)).sum := by
  have recurrence := cone_layer_anchored_numerical (finListing (n + 2)) ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun wrong => by have values : (1 : Nat) = 0 := congrArg Fin.val wrong; omega) k
  have bound : (finListing (n + 2)).elements.length - 1 = n + 1 := by rw [fin_listing_length]; omega
  rw [bound] at recurrence
  have weights : ∀ i : Fin (n + 1),
      Binomial ((finListing (n + 2)).elements.length - 2) i.val * (i.val + 1) * ConeNumber (i.val + 1) *
        ConeBlockNumber (n + 1 - (i.val + 1)) k =
      Binomial n i.val * (i.val + 1) * ConeNumber (i.val + 1) * ConeBlockNumber (n - i.val) k := by
    intro i
    rw [fin_listing_length, Nat.add_sub_cancel]
    have subtract : n + 1 - (i.val + 1) = n - i.val := by omega
    rw [subtract]
  exact recurrence.trans (congrArg List.sum (List.map_congr_left (fun i _ => weights i)))

theorem cone_block_number_empty_positive (k : Nat) : ConeBlockNumber 0 (k + 1) = 0 :=
  cone_block_number_above_size 0 (k + 1) (by omega)

end ReducibleFlow.Formal

