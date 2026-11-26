module
public import SeseBlockPhiBijection
public import SeseFixedHeaderBlockCounting
public import ReturnSeriesGraphCounts

@[expose] public section

/-! Cardinalities of the actual flat return pairs on arbitrary atom labels.
Relabeling retains the physical feeder, including the header-parent case. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def seseFlatReturnPairListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (FlatReturnPair V h) :=
  subtypeListing (productListing (validFlatGraphListing vertices h) vertices) _

noncomputable def transportSeseFlatReturnPair {h : V} {j : W} (labels : LabelIso V W)
    (target : FiniteListing W) (roots : labels.forward h = j)
    (pair : FlatReturnPair V h) : FlatReturnPair W j := by
  let block : SeseFixedHeaderBlock V h :=
    ⟨(pair.val.1.val, pair.val.2), pair.val.1.property.2.2.1, pair.val.1.property.1, pair.property⟩
  let transported := transportSeseFixedHeaderBlock labels target roots block
  exact ⟨(transportFlatGraphAt labels target roots pair.val.1, labels.forward pair.val.2),
    transported.property.2.2⟩

theorem sese_flat_return_pair_transport_roundtrip {h : V} {j : W} (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W) (roots : labels.forward h = j)
    (pair : FlatReturnPair V h) :
    transportSeseFlatReturnPair labels.symm source (label_iso_backward_root labels roots)
      (transportSeseFlatReturnPair labels target roots pair) = pair := by
  apply Subtype.ext
  exact Prod.ext (flat_graph_transport_roundtrip labels source target roots pair.val.1)
    (labels.left_inverse pair.val.2)

theorem sese_flat_return_pair_count_relabel {h : V} {j : W} (source : FiniteListing V)
    (target : FiniteListing W) (labels : LabelIso V W) (roots : labels.forward h = j) :
    finiteCardinality ⟨seseFlatReturnPairListing source h⟩ =
      finiteCardinality ⟨seseFlatReturnPairListing target j⟩ := by
  apply cardinality_bijection _ _ (transportSeseFlatReturnPair labels target roots)
    (transportSeseFlatReturnPair labels.symm source (label_iso_backward_root labels roots))
  · exact sese_flat_return_pair_transport_roundtrip labels source target roots
  · intro pair
    apply Subtype.ext
    exact Prod.ext (flat_graph_transport_roundtrip labels.symm target source
      (label_iso_backward_root labels roots) pair.val.1) (labels.right_inverse pair.val.2)

theorem sese_flat_return_pair_number (n : Nat) :
    finiteCardinality ⟨seseFlatReturnPairListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩ =
      ReturnLeafNumber n :=
  cardinality_bijection _ _ returnPairToLeaf
    (returnLeafToPair (finListing (n + 1)).elements (finListing (n + 1)).complete)
    (return_pair_leaf_pair (finListing (n + 1)).elements (finListing (n + 1)).complete)
    (return_leaf_pair_leaf (finListing (n + 1)).elements (finListing (n + 1)).complete)

theorem sese_flat_return_pair_count_by_size (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨seseFlatReturnPairListing vertices h⟩ =
      ReturnLeafNumber (vertices.elements.length - 1) := by
  have positive := finite_listing_positive vertices h
  let target := finListing (vertices.elements.length - 1 + 1)
  let root : Fin (vertices.elements.length - 1 + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let labels := equalSizeRootedLabelIso vertices target (by rw [fin_listing_length]; omega) h root
  exact (sese_flat_return_pair_count_relabel vertices target labels
    (equal_size_rooted_labels vertices target (by rw [fin_listing_length]; omega))).trans
      (sese_flat_return_pair_number (vertices.elements.length - 1))

end ReducibleFlow.Formal

