module
public import EquivariantMarkedPoolInventoryCounting
public import ReachableSinkRestrictions

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v z
variable {B : Type u} {I : Type v} {J : Type z}

abbrev EquivariantRestrictedSinkCross (owner : B → J) (marked : J → Prop)
    (tailPermutation : LabelIso B B) (targetPermutation : LabelIso I I) :=
  {cross : InvariantPredicate (tailPermutation.product targetPermutation) //
    ∀ tail head, marked (owner tail) → ¬ cross.val (tail, head)}

noncomputable def equivariantRestrictedSinkCrossListing (tails : FiniteListing B) (heads : FiniteListing I)
    (owner : B → J) (marked : J → Prop)
    (tailPermutation : LabelIso B B) (targetPermutation : LabelIso I I) :
    FiniteListing (EquivariantRestrictedSinkCross owner marked tailPermutation targetPermutation) :=
  subtypeListing (invariantPredicateListing (productListing tails heads) (tailPermutation.product targetPermutation)) _

def equivariantRestrictedSinkCrossEncode (owner : B → J)
    (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J)
    (targetPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marked : InvariantPredicate headPermutation)
    (cross : EquivariantRestrictedSinkCross owner marked.val tailPermutation targetPermutation) :
    InvariantPredicate ((invariantSubsetPermutation tailPermutation
      (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes marked))).product targetPermutation) :=
  ⟨fun pair => cross.val.val (pair.fst.val, pair.snd),
    fun pair => cross.val.property (pair.fst.val, pair.snd)⟩

noncomputable def equivariantRestrictedSinkCrossDecode (owner : B → J)
    (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J)
    (targetPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marked : InvariantPredicate headPermutation)
    (bits : InvariantPredicate ((invariantSubsetPermutation tailPermutation
      (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes marked))).product targetPermutation)) :
    EquivariantRestrictedSinkCross owner marked.val tailPermutation targetPermutation := by
  classical
  dsimp only [complementInvariantPredicate, ownerPullbackInvariantPredicate] at bits
  let raw := restrictedSinkCrossDecode owner marked.val bits.val
  let allowed := complementInvariantPredicate tailPermutation
    (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes marked)
  refine ⟨⟨raw.val, ?_⟩, raw.property⟩
  intro pair
  change (if present : ¬ marked.val (owner pair.fst) then bits.val (⟨pair.fst, present⟩, pair.snd) else False) ↔
    (if present : ¬ marked.val (owner (tailPermutation.forward pair.fst)) then
      bits.val (⟨tailPermutation.forward pair.fst, present⟩, targetPermutation.forward pair.snd) else False)
  by_cases present : ¬ marked.val (owner pair.fst)
  · have next : ¬ marked.val (owner (tailPermutation.forward pair.fst)) :=
      (allowed.property pair.fst).mp present
    rw [dif_pos present, dif_pos next]
    exact bits.property (⟨pair.fst, present⟩, pair.snd)
  · have next : ¬ ¬ marked.val (owner (tailPermutation.forward pair.fst)) :=
      fun found => present ((allowed.property pair.fst).mpr found)
    rw [dif_neg present, dif_neg next]

theorem equivariant_restricted_sink_cross_decode_encode (owner : B → J)
    (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J)
    (targetPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marked : InvariantPredicate headPermutation)
    (cross : EquivariantRestrictedSinkCross owner marked.val tailPermutation targetPermutation) :
    equivariantRestrictedSinkCrossDecode owner tailPermutation headPermutation targetPermutation commutes marked
      (equivariantRestrictedSinkCrossEncode owner tailPermutation headPermutation targetPermutation commutes marked cross) = cross := by
  classical
  apply Subtype.ext
  apply Subtype.ext
  funext pair
  change (if allowed : ¬ marked.val (owner pair.fst) then cross.val.val (pair.fst, pair.snd) else False) = cross.val.val pair
  by_cases allowed : ¬ marked.val (owner pair.fst)
  · rw [dif_pos allowed]
  · rw [dif_neg allowed]
    apply propext
    exact ⟨False.elim, cross.property pair.fst pair.snd (Classical.byContradiction allowed)⟩

theorem equivariant_restricted_sink_cross_encode_decode (owner : B → J)
    (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J)
    (targetPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marked : InvariantPredicate headPermutation)
    (bits : InvariantPredicate ((invariantSubsetPermutation tailPermutation
      (complementInvariantPredicate tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes marked))).product targetPermutation)) :
    equivariantRestrictedSinkCrossEncode owner tailPermutation headPermutation targetPermutation commutes marked
      (equivariantRestrictedSinkCrossDecode owner tailPermutation headPermutation targetPermutation commutes marked bits) = bits := by
  classical
  dsimp only [complementInvariantPredicate, ownerPullbackInvariantPredicate] at bits
  apply Subtype.ext
  funext pair
  change {tail : B // ¬ marked.val (owner tail)} × I at pair
  change (if allowed : ¬ marked.val (owner pair.fst.val) then bits.val (⟨pair.fst.val, allowed⟩, pair.snd) else False) = bits.val pair
  rw [dif_pos pair.fst.property]

noncomputable def equivariantRestrictedSinkCrossLabels (owner : B → J)
    (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J)
    (targetPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marked : InvariantPredicate headPermutation) :
    LabelIso (EquivariantRestrictedSinkCross owner marked.val tailPermutation targetPermutation)
      (InvariantPredicate ((invariantSubsetPermutation tailPermutation
        (complementInvariantPredicate tailPermutation
          (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes marked))).product targetPermutation)) where
  forward := equivariantRestrictedSinkCrossEncode owner tailPermutation headPermutation targetPermutation commutes marked
  backward := equivariantRestrictedSinkCrossDecode owner tailPermutation headPermutation targetPermutation commutes marked
  left_inverse := equivariant_restricted_sink_cross_decode_encode owner tailPermutation headPermutation targetPermutation commutes marked
  right_inverse := equivariant_restricted_sink_cross_encode_decode owner tailPermutation headPermutation targetPermutation commutes marked

/-- Exactly the unmarked tails remain free, as whole permutation orbits;
no marked tail is counted as an independent cross-edge choice. -/
theorem equivariant_restricted_sink_cross_count (tails : FiniteListing B) (heads : FiniteListing I)
    (owner : B → J) (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J)
    (targetPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marked : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantRestrictedSinkCrossListing tails heads owner marked.val tailPermutation targetPermutation⟩ =
      finiteCardinality ⟨invariantPredicateListing
        (productListing (subtypeListing tails (fun tail => ¬ marked.val (owner tail))) heads)
        ((invariantSubsetPermutation tailPermutation
          (complementInvariantPredicate tailPermutation
            (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes marked))).product targetPermutation)⟩ := by
  let labels := equivariantRestrictedSinkCrossLabels owner tailPermutation headPermutation targetPermutation commutes marked
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

theorem equivariant_restricted_sink_cross_cycle_kernel (tails : FiniteListing B) (heads : FiniteListing I)
    (owner : B → J) (tailPermutation : LabelIso B B) (headPermutation : LabelIso J J)
    (targetPermutation : LabelIso I I)
    (commutes : ∀ tail, owner (tailPermutation.forward tail) = headPermutation.forward (owner tail))
    (marked : InvariantPredicate headPermutation) :
    finiteCardinality ⟨equivariantRestrictedSinkCrossListing tails heads owner marked.val tailPermutation targetPermutation⟩ =
      2 ^ PermutationOrbitCrossKernel (subtypeListing tails (fun tail => ¬ marked.val (owner tail))) heads
        (invariantSubsetPermutation tailPermutation
          (complementInvariantPredicate tailPermutation
            (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes marked))) targetPermutation :=
  (equivariant_restricted_sink_cross_count tails heads owner tailPermutation headPermutation targetPermutation commutes marked).trans
    (finite_invariant_cross_edge_kernel _ heads _ targetPermutation)

end ReducibleFlow.Formal

