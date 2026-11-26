module
public import EquivariantReachableInventoryRelabeling
public import EquivariantSourceInventoryRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V W : Type u}

open Classical

theorem invariant_selection_full_relabel_iff (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (source : InvariantPredicate first) (target : InvariantPredicate second)
    (compatible : ∀ v, source.val v ↔ target.val (labels.forward v)) :
    source = allInvariantPredicate first ↔ target = allInvariantPredicate second := by
  constructor
  · intro full
    apply Subtype.ext
    funext vertex
    apply propext
    constructor
    · intro _
      exact True.intro
    · intro _
      have member : source.val (labels.backward vertex) := by
        rw [full]
        exact True.intro
      have mapped := (compatible (labels.backward vertex)).mp member
      rw [labels.right_inverse] at mapped
      exact mapped
  · intro full
    apply Subtype.ext
    funext vertex
    apply propext
    constructor
    · intro _
      exact True.intro
    · intro _
      apply (compatible vertex).mpr
      rw [full]
      exact True.intro

theorem equivariant_inventory_reached_coefficient_relabel (sourceVertices : FiniteListing V)
    (targetVertices : FiniteListing W) (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (source : InvariantPredicate first) (target : InvariantPredicate second)
    (compatible : ∀ v, source.val v ↔ target.val (labels.forward v))
    (inventory leftInventory rightInventory : Nat → Nat) :
    equivariantInventoryReachedCoefficient sourceVertices first source inventory leftInventory rightInventory =
      equivariantInventoryReachedCoefficient targetVertices second target inventory leftInventory rightInventory := by
  let selectedLabels := restrictedLabelIso labels source.val target.val compatible
  have selectedSize := bijection_listing_length (subtypeListing sourceVertices source.val)
    (subtypeListing targetVertices target.val) selectedLabels.forward selectedLabels.backward
    selectedLabels.left_inverse selectedLabels.right_inverse
  have complementCompatible : ∀ v, ¬ source.val v ↔ ¬ target.val (labels.forward v) :=
    fun v => ⟨fun missing member => missing ((compatible v).mpr member),
      fun missing member => missing ((compatible v).mp member)⟩
  let complementLabels := restrictedLabelIso labels (fun v => ¬ source.val v)
    (fun v => ¬ target.val v) complementCompatible
  have complementSize := bijection_listing_length (subtypeListing sourceVertices (fun v => ¬ source.val v))
    (subtypeListing targetVertices (fun v => ¬ target.val v)) complementLabels.forward complementLabels.backward
    complementLabels.left_inverse complementLabels.right_inverse
  have inputInventory := permutation_orbit_inventory_relabel
    (subtypeListing sourceVertices (fun v => ¬ source.val v))
    (subtypeListing targetVertices (fun v => ¬ target.val v)) complementLabels
    (invariantSubsetPermutation first (complementInvariantPredicate first source))
    (invariantSubsetPermutation second (complementInvariantPredicate second target))
    (restricted_equivariant_selection_labels_commute labels first second commutes
      (complementInvariantPredicate first source) (complementInvariantPredicate second target) complementCompatible)
  have allIff := invariant_selection_full_relabel_iff labels first second source target compatible
  unfold equivariantInventoryReachedCoefficient
  by_cases full : source = allInvariantPredicate first
  · rw [if_pos full, if_pos (allIff.mp full)]
  · have targetProper : target ≠ allInvariantPredicate second := fun equality => full (allIff.mpr equality)
    rw [if_neg full, if_neg targetProper, selectedSize, complementSize, inputInventory]

end ReducibleFlow.Formal

