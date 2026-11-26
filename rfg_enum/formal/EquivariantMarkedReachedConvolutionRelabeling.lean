module
public import EquivariantMarkedReachedCoefficientRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V W : Type u} {P : Type p}

open Classical

set_option maxHeartbeats 800000 in
theorem equivariant_marked_reached_inventory_convolution_relabel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (sourceVertices : FiniteListing V) (targetVertices : FiniteListing W)
    (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (sourceMarks source : InvariantPredicate first) (targetMarks target : InvariantPredicate second)
    (marks : ∀ vertex, sourceMarks.val vertex ↔ targetMarks.val (labels.forward vertex))
    (compatible : ∀ vertex, source.val vertex ↔ target.val (labels.forward vertex)) (inventory : Nat → Nat) :
    equivariantMarkedReachedInventoryConvolution pools poolPermutation sourceVertices first sourceMarks source inventory =
      equivariantMarkedReachedInventoryConvolution pools poolPermutation targetVertices second targetMarks target inventory := by
  let sourceLeft := subtypeListing sourceVertices source.val
  let sourceRight := subtypeListing sourceVertices (fun vertex => ¬ source.val vertex)
  let targetLeft := subtypeListing targetVertices target.val
  let targetRight := subtypeListing targetVertices (fun vertex => ¬ target.val vertex)
  let sourceLeftPerm := invariantSubsetPermutation first source
  let targetLeftPerm := invariantSubsetPermutation second target
  let sourceRightPerm := invariantSubsetPermutation first (complementInvariantPredicate first source)
  let targetRightPerm := invariantSubsetPermutation second (complementInvariantPredicate second target)
  let sourceLeftMarks := invariantPredicateRestriction first source sourceMarks
  let targetLeftMarks := invariantPredicateRestriction second target targetMarks
  let sourceRightMarks := invariantPredicateRestriction first (complementInvariantPredicate first source) sourceMarks
  let targetRightMarks := invariantPredicateRestriction second (complementInvariantPredicate second target) targetMarks
  let selectedLabels := restrictedLabelIso labels source.val target.val compatible
  have selectedCommutes := restricted_equivariant_selection_labels_commute labels first second commutes source target compatible
  have selectedMarks : ∀ vertex, targetLeftMarks.val (selectedLabels.forward vertex) ↔ sourceLeftMarks.val vertex :=
    fun vertex => (marks vertex.val).symm
  have complementCompatible : ∀ vertex, ¬ source.val vertex ↔ ¬ target.val (labels.forward vertex) :=
    fun vertex => ⟨fun missing member => missing ((compatible vertex).mpr member),
      fun missing member => missing ((compatible vertex).mp member)⟩
  let complementLabels := restrictedLabelIso labels (fun vertex => ¬ source.val vertex)
    (fun vertex => ¬ target.val vertex) complementCompatible
  have complementCommutes := restricted_equivariant_selection_labels_commute labels first second commutes
    (complementInvariantPredicate first source) (complementInvariantPredicate second target) complementCompatible
  have complementMarks : ∀ vertex, targetRightMarks.val (complementLabels.forward vertex) ↔ sourceRightMarks.val vertex :=
    fun vertex => (marks vertex.val).symm
  let sourceLeftSupport := equivariantMarkedPartitionInventorySupportListing sourceLeft sourceLeftPerm sourceLeftMarks
  let sourceRightSupport := equivariantMarkedPartitionInventorySupportListing sourceRight sourceRightPerm sourceRightMarks
  let targetLeftSupport := equivariantMarkedPartitionInventorySupportListing targetLeft targetLeftPerm targetLeftMarks
  let targetRightSupport := equivariantMarkedPartitionInventorySupportListing targetRight targetRightPerm targetRightMarks
  let leftLabels := equivariantMarkedInventorySupportRelabelLabels sourceLeft targetLeft selectedLabels
    sourceLeftPerm targetLeftPerm selectedCommutes sourceLeftMarks targetLeftMarks selectedMarks
  let rightLabels := equivariantMarkedInventorySupportRelabelLabels sourceRight targetRight complementLabels
    sourceRightPerm targetRightPerm complementCommutes sourceRightMarks targetRightMarks complementMarks
  let sourceWeight := fun pair : EquivariantMarkedPartitionInventorySupport sourceLeft sourceLeftPerm sourceLeftMarks ×
      EquivariantMarkedPartitionInventorySupport sourceRight sourceRightPerm sourceRightMarks =>
    EquivariantMarkedReachableInventoryNumber pools poolPermutation sourceLeft sourceLeftPerm sourceLeftMarks pair.fst.val *
      EquivariantFixedMarkedSinkInventoryNumber sourceRight sourceRightPerm sourceRightMarks pair.snd.val *
      equivariantInventoryMarkedReachedCoefficient sourceVertices first sourceMarks source inventory pair.fst.val pair.snd.val
  let targetWeight := fun pair : EquivariantMarkedPartitionInventorySupport targetLeft targetLeftPerm targetLeftMarks ×
      EquivariantMarkedPartitionInventorySupport targetRight targetRightPerm targetRightMarks =>
    EquivariantMarkedReachableInventoryNumber pools poolPermutation targetLeft targetLeftPerm targetLeftMarks pair.fst.val *
      EquivariantFixedMarkedSinkInventoryNumber targetRight targetRightPerm targetRightMarks pair.snd.val *
      equivariantInventoryMarkedReachedCoefficient targetVertices second targetMarks target inventory pair.fst.val pair.snd.val
  have transported := weighted_sum_relabel_integer (productListing sourceLeftSupport sourceRightSupport)
    (productListing targetLeftSupport targetRightSupport) (pairLabelIso leftLabels rightLabels) sourceWeight targetWeight (by
      intro pair
      change EquivariantMarkedReachableInventoryNumber pools poolPermutation sourceLeft sourceLeftPerm sourceLeftMarks pair.fst.val *
        EquivariantFixedMarkedSinkInventoryNumber sourceRight sourceRightPerm sourceRightMarks pair.snd.val *
        equivariantInventoryMarkedReachedCoefficient sourceVertices first sourceMarks source inventory pair.fst.val pair.snd.val =
        EquivariantMarkedReachableInventoryNumber pools poolPermutation targetLeft targetLeftPerm targetLeftMarks pair.fst.val *
        EquivariantFixedMarkedSinkInventoryNumber targetRight targetRightPerm targetRightMarks pair.snd.val *
        equivariantInventoryMarkedReachedCoefficient targetVertices second targetMarks target inventory pair.fst.val pair.snd.val
      rw [equivariant_marked_reachable_inventory_number_relabel pools poolPermutation sourceLeft targetLeft selectedLabels
        sourceLeftPerm targetLeftPerm selectedCommutes sourceLeftMarks targetLeftMarks selectedMarks pair.fst.val,
        equivariant_fixed_marked_sink_inventory_number_relabel sourceRight targetRight complementLabels
          sourceRightPerm targetRightPerm complementCommutes sourceRightMarks targetRightMarks complementMarks pair.snd.val,
        equivariant_inventory_marked_reached_coefficient_relabel sourceVertices targetVertices labels first second commutes
          sourceMarks source targetMarks target marks compatible inventory pair.fst.val pair.snd.val])
  exact (weighted_product_sum_integer sourceLeftSupport sourceRightSupport sourceWeight).symm.trans
    (transported.trans (weighted_product_sum_integer targetLeftSupport targetRightSupport targetWeight))

end ReducibleFlow.Formal

