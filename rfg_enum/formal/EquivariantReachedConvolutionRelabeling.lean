module
public import EquivariantReachedCoefficientRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V W : Type u} {P : Type p}

open Classical

set_option maxHeartbeats 600000 in
/-- The complete finite reached-support convolution is invariant under a conjugacy
carrying the selected input vertices onto the selected target vertices. -/
theorem equivariant_reached_inventory_convolution_relabel (pools : FiniteListing P)
    (poolPermutation : LabelIso P P) (sourceVertices : FiniteListing V)
    (targetVertices : FiniteListing W) (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (source : InvariantPredicate first) (target : InvariantPredicate second)
    (compatible : ∀ v, source.val v ↔ target.val (labels.forward v)) (inventory : Nat → Nat) :
    equivariantReachedInventoryConvolution pools poolPermutation sourceVertices first source inventory =
      equivariantReachedInventoryConvolution pools poolPermutation targetVertices second target inventory := by
  let sourceLeft := subtypeListing sourceVertices source.val
  let sourceRight := subtypeListing sourceVertices (fun v => ¬ source.val v)
  let targetLeft := subtypeListing targetVertices target.val
  let targetRight := subtypeListing targetVertices (fun v => ¬ target.val v)
  let sourceLeftPerm := invariantSubsetPermutation first source
  let targetLeftPerm := invariantSubsetPermutation second target
  let sourceRightPerm := invariantSubsetPermutation first (complementInvariantPredicate first source)
  let targetRightPerm := invariantSubsetPermutation second (complementInvariantPredicate second target)
  let selectedLabels := restrictedLabelIso labels source.val target.val compatible
  have selectedCommutes := restricted_equivariant_selection_labels_commute labels first second commutes
    source target compatible
  have complementCompatible : ∀ v, ¬ source.val v ↔ ¬ target.val (labels.forward v) :=
    fun v => ⟨fun missing member => missing ((compatible v).mpr member),
      fun missing member => missing ((compatible v).mp member)⟩
  let complementLabels := restrictedLabelIso labels (fun v => ¬ source.val v)
    (fun v => ¬ target.val v) complementCompatible
  have complementCommutes := restricted_equivariant_selection_labels_commute labels first second commutes
    (complementInvariantPredicate first source) (complementInvariantPredicate second target) complementCompatible
  let sourceLeftSupport := equivariantPartitionInventorySupportListing sourceLeft sourceLeftPerm
  let sourceRightSupport := equivariantPartitionInventorySupportListing sourceRight sourceRightPerm
  let targetLeftSupport := equivariantPartitionInventorySupportListing targetLeft targetLeftPerm
  let targetRightSupport := equivariantPartitionInventorySupportListing targetRight targetRightPerm
  let leftLabels := equivariantInventorySupportRelabelLabels sourceLeft targetLeft selectedLabels
    sourceLeftPerm targetLeftPerm selectedCommutes
  let rightLabels := equivariantInventorySupportRelabelLabels sourceRight targetRight complementLabels
    sourceRightPerm targetRightPerm complementCommutes
  let sourceWeight := fun pair : EquivariantPartitionInventorySupport sourceLeft sourceLeftPerm ×
      EquivariantPartitionInventorySupport sourceRight sourceRightPerm =>
    (EquivariantReachableInventoryNumber pools poolPermutation sourceLeft sourceLeftPerm pair.fst.val : Int) *
      (EquivariantAcyclicInventoryNumber sourceRight sourceRightPerm pair.snd.val : Int) *
      equivariantInventoryReachedCoefficient sourceVertices first source inventory pair.fst.val pair.snd.val
  let targetWeight := fun pair : EquivariantPartitionInventorySupport targetLeft targetLeftPerm ×
      EquivariantPartitionInventorySupport targetRight targetRightPerm =>
    (EquivariantReachableInventoryNumber pools poolPermutation targetLeft targetLeftPerm pair.fst.val : Int) *
      (EquivariantAcyclicInventoryNumber targetRight targetRightPerm pair.snd.val : Int) *
      equivariantInventoryReachedCoefficient targetVertices second target inventory pair.fst.val pair.snd.val
  have transported := weighted_sum_relabel_integer (productListing sourceLeftSupport sourceRightSupport)
    (productListing targetLeftSupport targetRightSupport) (pairLabelIso leftLabels rightLabels)
    sourceWeight targetWeight (by
      intro pair
      change (EquivariantReachableInventoryNumber pools poolPermutation sourceLeft sourceLeftPerm pair.fst.val : Int) *
        (EquivariantAcyclicInventoryNumber sourceRight sourceRightPerm pair.snd.val : Int) *
        equivariantInventoryReachedCoefficient sourceVertices first source inventory pair.fst.val pair.snd.val =
        (EquivariantReachableInventoryNumber pools poolPermutation targetLeft targetLeftPerm pair.fst.val : Int) *
        (EquivariantAcyclicInventoryNumber targetRight targetRightPerm pair.snd.val : Int) *
        equivariantInventoryReachedCoefficient targetVertices second target inventory pair.fst.val pair.snd.val
      rw [equivariant_reachable_inventory_number_relabel pools poolPermutation sourceLeft targetLeft selectedLabels
        sourceLeftPerm targetLeftPerm selectedCommutes pair.fst.val,
        equivariant_acyclic_inventory_number_relabel sourceRight targetRight complementLabels
          sourceRightPerm targetRightPerm complementCommutes pair.snd.val,
        equivariant_inventory_reached_coefficient_relabel sourceVertices targetVertices labels first second
          commutes source target compatible inventory pair.fst.val pair.snd.val])
  exact (weighted_product_sum_integer sourceLeftSupport sourceRightSupport sourceWeight).symm.trans
    (transported.trans (weighted_product_sum_integer targetLeftSupport targetRightSupport targetWeight))

end ReducibleFlow.Formal

