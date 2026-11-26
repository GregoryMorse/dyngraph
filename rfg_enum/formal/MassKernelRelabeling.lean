module
public import UnrootedAnchorPartitions

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

open Classical

def transportRetainedPredicate (iso : LabelIso V W) (allowed : V → Prop) : W → Prop :=
  fun v => allowed (iso.backward v)

def retainedPredicateLabels (iso : LabelIso V W) : LabelIso (V → Prop) (W → Prop) where
  forward := transportRetainedPredicate iso
  backward allowed := fun v => allowed (iso.forward v)
  left_inverse allowed := by funext v; exact congrArg allowed (iso.left_inverse v)
  right_inverse allowed := by funext v; exact congrArg allowed (iso.right_inverse v)

def retainedVertexLabels (iso : LabelIso V W) (allowed : V → Prop) :
    LabelIso {v : V // allowed v} {v : W // transportRetainedPredicate iso allowed v} where
  forward v := ⟨iso.forward v.val, by
    change allowed (iso.backward (iso.forward v.val))
    rw [iso.left_inverse v.val]
    exact v.property⟩
  backward v := ⟨iso.backward v.val, v.property⟩
  left_inverse v := Subtype.ext (iso.left_inverse v.val)
  right_inverse v := Subtype.ext (iso.right_inverse v.val)

theorem retained_selection_size_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (allowed : V → Prop) :
    selectionSize source.elements allowed =
      selectionSize target.elements (transportRetainedPredicate iso allowed) := by
  rw [← selection_size_listing source allowed,
    ← selection_size_listing target (transportRetainedPredicate iso allowed)]
  exact bijection_listing_length _ _ (retainedVertexLabels iso allowed).forward
    (retainedVertexLabels iso allowed).backward (retainedVertexLabels iso allowed).left_inverse
    (retainedVertexLabels iso allowed).right_inverse

theorem retained_block_mass_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (allowed : V → Prop) :
    retainedBlockTotalMass source first allowed =
      retainedBlockTotalMass target second (transportRetainedPredicate iso allowed) :=
  weighted_sum_relabel _ _ (retainedVertexLabels iso allowed) _ _ (fun v => weights v.val)

theorem block_unsigned_mass_factor_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (allowed : V → Prop) :
    blockUnsignedMassFactor source first allowed =
      blockUnsignedMassFactor target second (transportRetainedPredicate iso allowed) := by
  have size := bijection_listing_length source target iso.forward iso.backward iso.left_inverse iso.right_inverse
  have count := retained_selection_size_relabel source target iso allowed
  have retained := retained_block_mass_relabel source target iso first second weights allowed
  have capacity := weighted_sum_relabel (subtypeListing source allowed)
    (subtypeListing target (transportRetainedPredicate iso allowed)) (retainedVertexLabels iso allowed)
    (fun v => 2 ^ first v.val - 1) (fun v => 2 ^ second v.val - 1)
    (fun v => congrArg (fun m => 2 ^ m - 1) (weights v.val))
  have roots := weighted_sum_relabel (subtypeListing source allowed)
    (subtypeListing target (transportRetainedPredicate iso allowed)) (retainedVertexLabels iso allowed)
    (fun v => (2 ^ first v.val - 1) * 2 ^ (retainedBlockTotalMass source first allowed - first v.val))
    (fun v => (2 ^ second v.val - 1) *
      2 ^ (retainedBlockTotalMass target second (transportRetainedPredicate iso allowed) - second v.val))
    (fun v => by rw [retained, weights v.val]; rfl)
  unfold blockUnsignedMassFactor
  rw [size, count, capacity, roots]

theorem block_signed_mass_factor_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (allowed : V → Prop) :
    blockSignedMassFactor source first allowed =
      blockSignedMassFactor target second (transportRetainedPredicate iso allowed) := by
  unfold blockSignedMassFactor
  rw [bijection_listing_length source target iso.forward iso.backward iso.left_inverse iso.right_inverse,
    retained_selection_size_relabel source target iso allowed,
    block_unsigned_mass_factor_relabel source target iso first second weights allowed]

/-- The evaluated block kernel depends only on the multiset of masses.
All retained subsets, root sums, signs and capacities are transported. -/
theorem block_mass_kernel_relabel (source : FiniteListing V) (target : FiniteListing W)
    (iso : LabelIso V W) (first : V → Nat) (second : W → Nat)
    (weights : ∀ v, first v = second (iso.forward v)) (t : Nat) :
    blockMassKernel source first t = blockMassKernel target second t := by
  apply weighted_sum_relabel_integer (predicateListing source.elements source.complete)
    (predicateListing target.elements target.complete) (retainedPredicateLabels iso)
  intro allowed
  change (if retainedBlockTotalMass source first allowed = t then
    blockSignedMassFactor source first allowed else 0) =
    (if retainedBlockTotalMass target second (transportRetainedPredicate iso allowed) = t then
      blockSignedMassFactor target second (transportRetainedPredicate iso allowed) else 0)
  rw [retained_block_mass_relabel source target iso first second weights allowed,
    block_signed_mass_factor_relabel source target iso first second weights allowed]

noncomputable def listBlockMassKernel (weights : List Nat) (t : Nat) : Int :=
  blockMassKernel (finListing weights.length) (fun i => weights[i.val]'i.isLt) t

theorem block_mass_list_state (vertices : FiniteListing V) (mass : V → Nat) (t : Nat) :
    blockMassKernel vertices mass t = listBlockMassKernel (vertices.elements.map mass) t := by
  apply block_mass_kernel_relabel vertices (finListing (vertices.elements.map mass).length)
    (listingMassLabels vertices mass)
  intro v
  have weight := listing_mass_backward_weight vertices mass ((listingMassLabels vertices mass).forward v)
  rw [(listingMassLabels vertices mass).left_inverse v] at weight
  exact weight.symm

theorem block_mass_sorted_state (vertices : FiniteListing V) (mass : V → Nat) (t : Nat) :
    blockMassKernel vertices mass t = listBlockMassKernel (sortedMassList (vertices.elements.map mass)) t := by
  have reorder := block_mass_kernel_relabel vertices (sortedMassVertexListing vertices mass)
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ mass mass (fun _ => rfl) t
  exact reorder.trans ((block_mass_list_state (sortedMassVertexListing vertices mass) mass t).trans
    (congrArg (fun state => listBlockMassKernel state t) (sorted_vertex_masses vertices mass)))

end ReducibleFlow.Formal

