module
public import PermutationPeriodCoordinates

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem permutation_orbit_representative_exists (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :
    ∃ v, permutationOrbitOf permutation v = orbit := by
  induction orbit using Quotient.inductionOn with
  | h v => exact ⟨v, rfl⟩

noncomputable def permutationOrbitRepresentative (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) : V :=
  Classical.choose (permutation_orbit_representative_exists permutation orbit)

theorem permutation_orbit_representative_member (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :
    permutationOrbitOf permutation (permutationOrbitRepresentative permutation orbit) = orbit :=
  Classical.choose_spec (permutation_orbit_representative_exists permutation orbit)

abbrev OrbitVertexFiber (permutation : LabelIso V V) (orbit : PermutationOrbit permutation) :=
  {v : V // permutationOrbitOf permutation v = orbit}

theorem orbit_vertex_coordinate_exists (permutation : LabelIso V V) (orbit : PermutationOrbit permutation)
    (period : Nat) (uniform : ∀ v, ExactPermutationPeriod permutation v period) (v : OrbitVertexFiber permutation orbit) :
    ∃ i : Fin period, (permutation.power i.val).forward (permutationOrbitRepresentative permutation orbit) = v.val :=
  exact_period_orbit_coordinate (uniform _) (permutation_orbit_eq_iff.mp
    ((permutation_orbit_representative_member permutation orbit).trans v.property.symm))

noncomputable def orbitVertexCoordinate (permutation : LabelIso V V) (orbit : PermutationOrbit permutation)
    (period : Nat) (uniform : ∀ v, ExactPermutationPeriod permutation v period) (v : OrbitVertexFiber permutation orbit) :
    Fin period := Classical.choose (orbit_vertex_coordinate_exists permutation orbit period uniform v)

theorem orbit_vertex_coordinate_power (permutation : LabelIso V V) (orbit : PermutationOrbit permutation)
    (period : Nat) (uniform : ∀ v, ExactPermutationPeriod permutation v period) (v : OrbitVertexFiber permutation orbit) :
    (permutation.power (orbitVertexCoordinate permutation orbit period uniform v).val).forward
      (permutationOrbitRepresentative permutation orbit) = v.val :=
  Classical.choose_spec (orbit_vertex_coordinate_exists permutation orbit period uniform v)

noncomputable def orbitVertexFiberLabels (permutation : LabelIso V V) (orbit : PermutationOrbit permutation)
    (period : Nat) (uniform : ∀ v, ExactPermutationPeriod permutation v period) :
    LabelIso (Fin period) (OrbitVertexFiber permutation orbit) where
  forward := fun i => ⟨(permutation.power i.val).forward (permutationOrbitRepresentative permutation orbit),
    (permutation_orbit_eq_iff.mpr (same_permutation_orbit_symm
      (label_power_in_orbit permutation i.val _))).trans (permutation_orbit_representative_member permutation orbit)⟩
  backward := orbitVertexCoordinate permutation orbit period uniform
  left_inverse := by
    intro i
    apply exact_period_powers_injective permutation (permutationOrbitRepresentative permutation orbit) period (uniform _)
    exact orbit_vertex_coordinate_power permutation orbit period uniform _
  right_inverse := fun v => Subtype.ext (orbit_vertex_coordinate_power permutation orbit period uniform v)

def orbitVertexPartitionLabels (permutation : LabelIso V V) :
    LabelIso V (Sigma (OrbitVertexFiber permutation)) where
  forward := fun v => ⟨permutationOrbitOf permutation v, ⟨v, rfl⟩⟩
  backward := fun data => data.snd.val
  left_inverse := fun _ => rfl
  right_inverse := by
    intro data
    obtain ⟨orbit, ⟨v, member⟩⟩ := data
    cases member
    rfl

noncomputable def orbitVertexFiberListing (vertices : FiniteListing V) (permutation : LabelIso V V)
    (orbit : PermutationOrbit permutation) : FiniteListing (OrbitVertexFiber permutation orbit) :=
  subtypeListing vertices _

theorem uniform_permutation_orbit_fiber_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (period : Nat) (uniform : ∀ v, ExactPermutationPeriod permutation v period) (orbit : PermutationOrbit permutation) :
    finiteCardinality ⟨orbitVertexFiberListing vertices permutation orbit⟩ = period := by
  let labels := orbitVertexFiberLabels permutation orbit period uniform
  have count := cardinality_bijection ⟨finListing period⟩ ⟨orbitVertexFiberListing vertices permutation orbit⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact count.symm.trans ((cardinality_from_listing ⟨finListing period⟩ (finListing period)).trans (fin_listing_length period))

/-- Uniform cycles partition the actual vertex family. No division or
orbit-size count is taken as an assumption. -/
theorem uniform_permutation_orbit_count (vertices : FiniteListing V) (permutation : LabelIso V V)
    (period : Nat) (uniform : ∀ v, ExactPermutationPeriod permutation v period) :
    finiteCardinality ⟨vertices⟩ =
      (quotientListing vertices (permutationOrbitSetoid permutation)).elements.length * period := by
  let orbits := quotientListing vertices (permutationOrbitSetoid permutation)
  let fibers := orbitVertexFiberListing vertices permutation
  let all := sigmaListing orbits fibers
  let labels := orbitVertexPartitionLabels permutation
  have counted := cardinality_bijection ⟨vertices⟩ ⟨all⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  have summed := cardinality_sigma orbits (fun orbit => ⟨fibers orbit⟩) ⟨all⟩
  exact counted.trans (summed.trans ((congrArg List.sum (List.map_congr_left (fun orbit _ =>
    uniform_permutation_orbit_fiber_count vertices permutation period uniform orbit))).trans (sum_map_constant _ _)))

end ReducibleFlow.Formal

