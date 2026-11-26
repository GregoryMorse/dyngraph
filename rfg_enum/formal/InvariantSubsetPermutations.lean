module
public import EquivariantSourceLayerKernel
public import SubsetRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v
variable {V : Type u} {I : Type v}

def invariantSubsetPermutation (permutation : LabelIso V V) (predicate : InvariantPredicate permutation) :
    LabelIso {v // predicate.val v} {v // predicate.val v} where
  forward := fun v => ⟨permutation.forward v.val, (predicate.property v.val).mp v.property⟩
  backward := fun v => ⟨permutation.backward v.val, (predicate.property (permutation.backward v.val)).mpr
    ((permutation.right_inverse v.val).symm ▸ v.property)⟩
  left_inverse := fun v => Subtype.ext (permutation.left_inverse v.val)
  right_inverse := fun v => Subtype.ext (permutation.right_inverse v.val)

def complementInvariantPredicate (permutation : LabelIso V V) (predicate : InvariantPredicate permutation) :
    InvariantPredicate permutation := ⟨fun v => ¬ predicate.val v,
      fun v => ⟨fun missing next => missing ((predicate.property v).mpr next),
        fun missing before => missing ((predicate.property v).mp before)⟩⟩

theorem invariant_subset_split_commutes (permutation : LabelIso V V)
    (predicate : InvariantPredicate permutation) (v : V) :
    (predicateLabelIso predicate.val).forward (permutation.forward v) =
      ((invariantSubsetPermutation permutation predicate).sum
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation predicate))).forward
          ((predicateLabelIso predicate.val).forward v) := by
  classical
  change predicateSplit predicate.val (permutation.forward v) =
    Sum.map (invariantSubsetPermutation permutation predicate).forward
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation predicate)).forward
        (predicateSplit predicate.val v)
  by_cases selected : predicate.val v
  · have selectedNext := (predicate.property v).mp selected
    unfold predicateSplit
    rw [dif_pos selected, dif_pos selectedNext]
    rfl
  · have notSelectedNext : ¬ predicate.val (permutation.forward v) :=
      fun next => selected ((predicate.property v).mpr next)
    unfold predicateSplit
    rw [dif_neg selected, dif_neg notSelectedNext]
    rfl

def ownerPullbackInvariantPredicate (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) : InvariantPredicate tailPermutation :=
  ⟨fun v => selected.val (owner v), fun v => by
    change selected.val (owner v) ↔ selected.val (owner (tailPermutation.forward v))
    rw [commutes]
    exact selected.property (owner v)⟩

def selectedHeaderOwner (owner : V → I) (selected : I → Prop) :
    {v // selected (owner v)} → {i // selected i} := fun v => ⟨owner v.val, v.property⟩

def complementHeaderOwner (owner : V → I) (selected : I → Prop) :
    {v // ¬ selected (owner v)} → {i // ¬ selected i} := fun v => ⟨owner v.val, v.property⟩

theorem selected_header_owner_split_commutes (owner : V → I) (selected : I → Prop) (v : V) :
    (predicateLabelIso selected).forward (owner v) =
      Sum.map (selectedHeaderOwner owner selected) (complementHeaderOwner owner selected)
        ((predicateLabelIso (fun v => selected (owner v))).forward v) := by
  classical
  change predicateSplit selected (owner v) =
    Sum.map (selectedHeaderOwner owner selected) (complementHeaderOwner owner selected)
      (predicateSplit (fun v => selected (owner v)) v)
  unfold predicateSplit
  by_cases member : selected (owner v)
  · rw [dif_pos member, dif_pos member]
    rfl
  · rw [dif_neg member, dif_neg member]
    rfl

theorem selected_header_owner_permutation_commutes (owner : V → I) (tailPermutation : LabelIso V V)
    (headPermutation : LabelIso I I)
    (commutes : ∀ v, owner (tailPermutation.forward v) = headPermutation.forward (owner v))
    (selected : InvariantPredicate headPermutation) (v : {v // selected.val (owner v)}) :
    selectedHeaderOwner owner selected.val
      ((invariantSubsetPermutation tailPermutation
        (ownerPullbackInvariantPredicate owner tailPermutation headPermutation commutes selected)).forward v) =
        (invariantSubsetPermutation headPermutation selected).forward (selectedHeaderOwner owner selected.val v) :=
  Subtype.ext (commutes v.val)

end ReducibleFlow.Formal

