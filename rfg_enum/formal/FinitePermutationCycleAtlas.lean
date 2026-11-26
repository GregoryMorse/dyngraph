module
public import FinitePermutationPeriods
public import OrbitCycleProfiles
public import EquivariantOrbitMaps

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem exact_period_positions_injective (permutation : LabelIso V V) (v : V) (period : Nat)
    (exactReturn : ExactPermutationPeriod permutation v period) (i j : Fin period)
    (same : (permutation.power i.val).forward v = (permutation.power j.val).forward v) : i = j := by
  apply Fin.ext
  by_cases first : i.val < j.val
  · have returned := power_collision_positive_return permutation v i.val j.val first same
    exact False.elim (exactReturn.2.2 (j.val - i.val) returned.1 (by have bound := j.isLt; omega) returned.2)
  · by_cases second : j.val < i.val
    · have returned := power_collision_positive_return permutation v j.val i.val second same.symm
      exact False.elim (exactReturn.2.2 (i.val - j.val) returned.1 (by have bound := i.isLt; omega) returned.2)
    · omega

noncomputable def finiteOrbitPeriod (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : Nat :=
  Classical.choose (finite_permutation_exact_period vertices permutation (permutationOrbitRepresentative permutation orbit))

theorem finite_orbit_period_exact (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) :
    ExactPermutationPeriod permutation (permutationOrbitRepresentative permutation orbit)
      (finiteOrbitPeriod vertices permutation orbit) :=
  (Classical.choose_spec (finite_permutation_exact_period vertices permutation
    (permutationOrbitRepresentative permutation orbit))).2

theorem finite_orbit_period_positive (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : 0 < finiteOrbitPeriod vertices permutation orbit :=
  (finite_orbit_period_exact vertices permutation orbit).1

theorem finite_orbit_period_bounded (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : finiteOrbitPeriod vertices permutation orbit ≤ vertices.elements.length :=
  (Classical.choose_spec (finite_permutation_exact_period vertices permutation
    (permutationOrbitRepresentative permutation orbit))).1

noncomputable def finiteOrbitPositionVertex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) (position : Fin (finiteOrbitPeriod vertices permutation orbit)) : V :=
  (permutation.power position.val).forward (permutationOrbitRepresentative permutation orbit)

theorem finite_orbit_position_member (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) (position : Fin (finiteOrbitPeriod vertices permutation orbit)) :
    permutationOrbitOf permutation (finiteOrbitPositionVertex vertices permutation orbit position) = orbit :=
  (permutation_orbit_eq_iff.mpr (label_power_in_orbit permutation position.val
    (permutationOrbitRepresentative permutation orbit))).symm.trans
      (permutation_orbit_representative_member permutation orbit)

theorem finite_orbit_position_representation (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) (v : V) (member : permutationOrbitOf permutation v = orbit) :
    ∃ position : Fin (finiteOrbitPeriod vertices permutation orbit),
      finiteOrbitPositionVertex vertices permutation orbit position = v := by
  have exactReturn := finite_orbit_period_exact vertices permutation orbit
  obtain ⟨n, represented⟩ := permutation_orbit_power_representation permutation
    (permutationOrbitRepresentative permutation orbit) v (finiteOrbitPeriod vertices permutation orbit)
    exactReturn.1 exactReturn.2.1 (permutation_orbit_eq_iff.mp
      ((permutation_orbit_representative_member permutation orbit).trans member.symm))
  exact ⟨⟨n % finiteOrbitPeriod vertices permutation orbit, Nat.mod_lt _ exactReturn.1⟩,
    (label_power_mod_return permutation (permutationOrbitRepresentative permutation orbit)
      (finiteOrbitPeriod vertices permutation orbit) n exactReturn.2.1).symm.trans represented⟩

noncomputable def finiteOrbitCoordinatesVertex (vertices : FiniteListing V) (permutation : LabelIso V V)
    (point : CyclicAtlasVertex (finiteOrbitPeriod vertices permutation)) : V :=
  finiteOrbitPositionVertex vertices permutation point.fst point.snd

theorem finite_orbit_coordinates_vertex_injective (vertices : FiniteListing V) (permutation : LabelIso V V)
    (first second : CyclicAtlasVertex (finiteOrbitPeriod vertices permutation))
    (same : finiteOrbitCoordinatesVertex vertices permutation first =
      finiteOrbitCoordinatesVertex vertices permutation second) : first = second := by
  rcases first with ⟨firstOrbit, firstPosition⟩
  rcases second with ⟨secondOrbit, secondPosition⟩
  have sameOrbit := (finite_orbit_position_member vertices permutation firstOrbit firstPosition).symm.trans
    ((congrArg (permutationOrbitOf permutation) same).trans
      (finite_orbit_position_member vertices permutation secondOrbit secondPosition))
  cases sameOrbit
  have samePosition := exact_period_positions_injective permutation
    (permutationOrbitRepresentative permutation firstOrbit) (finiteOrbitPeriod vertices permutation firstOrbit)
    (finite_orbit_period_exact vertices permutation firstOrbit) firstPosition secondPosition same
  cases samePosition
  rfl

theorem finite_orbit_coordinates_vertex_surjective (vertices : FiniteListing V) (permutation : LabelIso V V) (v : V) :
    ∃ point : CyclicAtlasVertex (finiteOrbitPeriod vertices permutation),
      finiteOrbitCoordinatesVertex vertices permutation point = v := by
  obtain ⟨position, represented⟩ := finite_orbit_position_representation vertices permutation
    (permutationOrbitOf permutation v) v rfl
  exact ⟨⟨permutationOrbitOf permutation v, position⟩, represented⟩

noncomputable def finitePermutationCycleLabels (vertices : FiniteListing V) (permutation : LabelIso V V) :
    LabelIso V (CyclicAtlasVertex (finiteOrbitPeriod vertices permutation)) where
  forward v := Classical.choose (finite_orbit_coordinates_vertex_surjective vertices permutation v)
  backward := finiteOrbitCoordinatesVertex vertices permutation
  left_inverse v := Classical.choose_spec (finite_orbit_coordinates_vertex_surjective vertices permutation v)
  right_inverse point := finite_orbit_coordinates_vertex_injective vertices permutation _ point
    (Classical.choose_spec (finite_orbit_coordinates_vertex_surjective vertices permutation
      (finiteOrbitCoordinatesVertex vertices permutation point)))

theorem finite_orbit_coordinates_vertex_commutes (vertices : FiniteListing V) (permutation : LabelIso V V)
    (point : CyclicAtlasVertex (finiteOrbitPeriod vertices permutation)) :
    finiteOrbitCoordinatesVertex vertices permutation
      ((cyclicAtlasPermutation (finiteOrbitPeriod vertices permutation)
        (finite_orbit_period_positive vertices permutation)).forward point) =
    permutation.forward (finiteOrbitCoordinatesVertex vertices permutation point) := by
  rcases point with ⟨orbit, position⟩
  change (permutation.power (((cyclicPermutation (finiteOrbitPeriod vertices permutation orbit)
      (finite_orbit_period_positive vertices permutation orbit)).forward position).val)).forward
      (permutationOrbitRepresentative permutation orbit) =
    permutation.forward ((permutation.power position.val).forward (permutationOrbitRepresentative permutation orbit))
  rw [cyclic_permutation_value]
  exact (label_power_mod_return permutation (permutationOrbitRepresentative permutation orbit)
    (finiteOrbitPeriod vertices permutation orbit) (position.val + 1)
    (finite_orbit_period_exact vertices permutation orbit).2.1).symm.trans
      (label_power_succ_apply permutation position.val (permutationOrbitRepresentative permutation orbit))

/-- Every finite permutation has a concrete conjugating cycle atlas.
The cycle indices are its actual orbit classes and the sizes are exact periods. -/
noncomputable def finitePermutationCycleAtlas (vertices : FiniteListing V) (permutation : LabelIso V V) :
    PermutationCycleAtlas permutation (finiteOrbitPeriod vertices permutation)
      (finite_orbit_period_positive vertices permutation) where
  labels := finitePermutationCycleLabels vertices permutation
  commutes v := by
    let labels := finitePermutationCycleLabels vertices permutation
    apply label_iso_backward_injective labels
    rw [labels.left_inverse]
    have transported := finite_orbit_coordinates_vertex_commutes vertices permutation (labels.forward v)
    change _ = permutation.forward (labels.backward (labels.forward v)) at transported
    rw [labels.left_inverse] at transported
    exact transported.symm

noncomputable def finiteOrbitPositionLabels (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) :
    LabelIso (Fin (finiteOrbitPeriod vertices permutation orbit)) (OrbitVertexFiber permutation orbit) where
  forward position := ⟨finiteOrbitPositionVertex vertices permutation orbit position,
    finite_orbit_position_member vertices permutation orbit position⟩
  backward v := Classical.choose (finite_orbit_position_representation vertices permutation orbit v.val v.property)
  left_inverse position := exact_period_positions_injective permutation
    (permutationOrbitRepresentative permutation orbit) (finiteOrbitPeriod vertices permutation orbit)
    (finite_orbit_period_exact vertices permutation orbit) _ position
    (Classical.choose_spec (finite_orbit_position_representation vertices permutation orbit
      (finiteOrbitPositionVertex vertices permutation orbit position)
      (finite_orbit_position_member vertices permutation orbit position)))
  right_inverse v := Subtype.ext
    (Classical.choose_spec (finite_orbit_position_representation vertices permutation orbit v.val v.property))

theorem finite_orbit_length_eq_period (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : PermutationOrbitLength vertices permutation orbit =
      finiteOrbitPeriod vertices permutation orbit := by
  let positions := finListing (finiteOrbitPeriod vertices permutation orbit)
  let labels := finiteOrbitPositionLabels vertices permutation orbit
  have counted := cardinality_bijection ⟨positions⟩ ⟨orbitVertexFiberListing vertices permutation orbit⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.symm.trans ((cardinality_from_listing ⟨positions⟩ positions).trans
    (fin_listing_length (finiteOrbitPeriod vertices permutation orbit)))

theorem finite_permutation_orbit_length_bounded (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : PermutationOrbitLength vertices permutation orbit ≤ vertices.elements.length := by
  rw [finite_orbit_length_eq_period]
  exact finite_orbit_period_bounded vertices permutation orbit

end ReducibleFlow.Formal

