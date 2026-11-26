module
public import EndpointFrameProfiles

@[expose] public section

/-! Lossless extension/restriction of actual invariant region selections.
Both maps preserve every physical vertex and the supplied permutation. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def endpointInvariantRegionExtend (permutation : LabelIso V V) (carrier : InvariantPredicate permutation)
    (selected : InvariantPredicate (invariantSubsetPermutation permutation carrier)) : InvariantPredicate permutation :=
  ⟨fun v => ∃ point : {v // carrier.val v}, point.val = v ∧ selected.val point, by
    intro v
    constructor
    · rintro ⟨point, same, member⟩
      cases same
      exact ⟨(invariantSubsetPermutation permutation carrier).forward point, rfl, (selected.property point).mp member⟩
    · rintro ⟨point, same, member⟩
      let restricted := invariantSubsetPermutation permutation carrier
      refine ⟨restricted.backward point, ?_, ?_⟩
      · change permutation.backward point.val = v
        exact (congrArg permutation.backward same).trans (permutation.left_inverse v)
      · exact (selected.property (restricted.backward point)).mpr ((restricted.right_inverse point).symm ▸ member)⟩

theorem endpoint_invariant_region_extension_supported (permutation : LabelIso V V) (carrier : InvariantPredicate permutation)
    (selected : InvariantPredicate (invariantSubsetPermutation permutation carrier)) (v : V)
    (member : (endpointInvariantRegionExtend permutation carrier selected).val v) : carrier.val v := by
  obtain ⟨point, same, _⟩ := member
  exact same ▸ point.property

theorem endpoint_invariant_region_extension_member_iff (permutation : LabelIso V V) (carrier : InvariantPredicate permutation)
    (selected : InvariantPredicate (invariantSubsetPermutation permutation carrier)) (v : {v // carrier.val v}) :
    (endpointInvariantRegionExtend permutation carrier selected).val v.val ↔ selected.val v := by
  constructor
  · rintro ⟨point, same, member⟩
    exact (Subtype.ext same : point = v) ▸ member
  · intro member
    exact ⟨v, rfl, member⟩

theorem endpoint_invariant_region_restrict_extend (permutation : LabelIso V V) (carrier : InvariantPredicate permutation)
    (selected : InvariantPredicate (invariantSubsetPermutation permutation carrier)) :
    invariantPredicateRestriction permutation carrier (endpointInvariantRegionExtend permutation carrier selected) = selected := by
  apply Subtype.ext
  funext v
  exact propext (endpoint_invariant_region_extension_member_iff permutation carrier selected v)

theorem endpoint_invariant_region_extend_restrict (permutation : LabelIso V V) (carrier selected : InvariantPredicate permutation)
    (contained : ∀ v, selected.val v → carrier.val v) :
    endpointInvariantRegionExtend permutation carrier (invariantPredicateRestriction permutation carrier selected) = selected := by
  apply Subtype.ext
  funext v
  apply propext
  constructor
  · rintro ⟨point, same, member⟩
    exact same ▸ member
  · intro member
    exact ⟨⟨v, contained v member⟩, rfl, member⟩

end ReducibleFlow.Formal

