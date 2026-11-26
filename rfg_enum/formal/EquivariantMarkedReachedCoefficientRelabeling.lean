module
public import EquivariantMarkedInventoryRelabeling
public import EquivariantReachedCoefficientRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}

open Classical

theorem equivariant_inventory_marked_reached_coefficient_relabel (sourceVertices : FiniteListing V)
    (targetVertices : FiniteListing W) (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ vertex, labels.forward (first.forward vertex) = second.forward (labels.forward vertex))
    (sourceMarks source : InvariantPredicate first) (targetMarks target : InvariantPredicate second)
    (marks : ∀ vertex, sourceMarks.val vertex ↔ targetMarks.val (labels.forward vertex))
    (compatible : ∀ vertex, source.val vertex ↔ target.val (labels.forward vertex))
    (inventory leftInventory rightInventory : Nat → Nat) :
    equivariantInventoryMarkedReachedCoefficient sourceVertices first sourceMarks source inventory leftInventory rightInventory =
      equivariantInventoryMarkedReachedCoefficient targetVertices second targetMarks target inventory leftInventory rightInventory := by
  let selectedLabels := restrictedLabelIso labels source.val target.val compatible
  have selectedSize := bijection_listing_length (subtypeListing sourceVertices source.val)
    (subtypeListing targetVertices target.val) selectedLabels.forward selectedLabels.backward
    selectedLabels.left_inverse selectedLabels.right_inverse
  have complementCompatible : ∀ vertex, ¬ source.val vertex ↔ ¬ target.val (labels.forward vertex) :=
    fun vertex => ⟨fun missing member => missing ((compatible vertex).mpr member),
      fun missing member => missing ((compatible vertex).mp member)⟩
  let complementLabels := restrictedLabelIso labels (fun vertex => ¬ source.val vertex)
    (fun vertex => ¬ target.val vertex) complementCompatible
  let sourcePermutation := invariantSubsetPermutation first (complementInvariantPredicate first source)
  let targetPermutation := invariantSubsetPermutation second (complementInvariantPredicate second target)
  have complementCommutes := restricted_equivariant_selection_labels_commute labels first second commutes
    (complementInvariantPredicate first source) (complementInvariantPredicate second target) complementCompatible
  let sourceTailMarks := equivariantMarkedUnreachedTailPredicate first sourceMarks source
  let targetTailMarks := equivariantMarkedUnreachedTailPredicate second targetMarks target
  have unmarkedCompatible : ∀ vertex : {vertex // ¬ source.val vertex},
      sourceTailMarks.val vertex ↔ targetTailMarks.val (complementLabels.forward vertex) :=
    fun vertex => ⟨fun missing member => missing ((marks vertex.val).mpr member),
      fun missing member => missing ((marks vertex.val).mp member)⟩
  let tailLabels := restrictedLabelIso complementLabels sourceTailMarks.val targetTailMarks.val unmarkedCompatible
  let sourceTails := subtypeListing (subtypeListing sourceVertices (fun vertex => ¬ source.val vertex))
    (fun vertex => ¬ sourceMarks.val vertex.val)
  let targetTails := subtypeListing (subtypeListing targetVertices (fun vertex => ¬ target.val vertex))
    (fun vertex => ¬ targetMarks.val vertex.val)
  have tailSize := bijection_listing_length sourceTails targetTails tailLabels.forward tailLabels.backward
    tailLabels.left_inverse tailLabels.right_inverse
  have tailInventory := permutation_orbit_inventory_relabel sourceTails targetTails tailLabels
    (invariantSubsetPermutation sourcePermutation sourceTailMarks)
    (invariantSubsetPermutation targetPermutation targetTailMarks)
    (restricted_equivariant_selection_labels_commute complementLabels sourcePermutation targetPermutation complementCommutes
      sourceTailMarks targetTailMarks unmarkedCompatible)
  have allIff := invariant_selection_full_relabel_iff labels first second source target compatible
  unfold equivariantInventoryMarkedReachedCoefficient
  by_cases full : source = allInvariantPredicate first
  · rw [if_pos full, if_pos (allIff.mp full)]
  · have targetProper : target ≠ allInvariantPredicate second := fun equality => full (allIff.mpr equality)
    rw [if_neg full, if_neg targetProper, selectedSize, tailSize, tailInventory]

end ReducibleFlow.Formal

