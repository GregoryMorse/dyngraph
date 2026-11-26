module
public import OrbitReturnCycleCorrespondence
public import CycleAtlasOrbitCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w z
variable {V : Type u} {W : Type w} {I : Type z}

theorem permutation_orbit_relabel (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    {a b : V} (same : SamePermutationOrbit first a b) :
    SamePermutationOrbit second (labels.forward a) (labels.forward b) :=
  reach_map labels.forward (fun a b step => by
    rcases step with next | previous
    · exact Or.inl ((congrArg labels.forward next).trans (commutes a))
    · exact Or.inr ((congrArg labels.forward previous).trans (commutes b))) same

def permutationOrbitRelabelLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v)) :
    LabelIso (PermutationOrbit first) (PermutationOrbit second) where
  forward := Quotient.lift (fun v => permutationOrbitOf second (labels.forward v))
    (fun _ _ same => Quotient.sound (permutation_orbit_relabel labels first second commutes same))
  backward := Quotient.lift (fun w => permutationOrbitOf first (labels.backward w))
    (fun _ _ same => Quotient.sound (permutation_orbit_relabel labels.symm second first
      (conjugate_backward_commutes labels first second commutes) same))
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact congrArg (permutationOrbitOf first) (labels.left_inverse v)
  right_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h w => exact congrArg (permutationOrbitOf second) (labels.right_inverse w)

def cyclicAtlasOrbitIndexLabels (sizes : I → Nat) (positive : ∀ i, 0 < sizes i) :
    LabelIso (PermutationOrbit (cyclicAtlasPermutation sizes positive)) I where
  forward := Quotient.lift Sigma.fst (fun a b same => (cyclic_atlas_orbit_iff_index sizes positive a b).mp same)
  backward := fun i => permutationOrbitOf (cyclicAtlasPermutation sizes positive) (cyclicAtlasOrigin sizes positive i)
  left_inverse := by
    intro orbit
    induction orbit using Quotient.inductionOn with
    | h v => exact Quotient.sound ((cyclic_atlas_orbit_iff_index sizes positive _ v).mpr rfl)
  right_inverse := fun _ => rfl

theorem cycle_atlas_exact_period {permutation : LabelIso V V} {sizes : I → Nat} {positive : ∀ i, 0 < sizes i}
    (atlas : PermutationCycleAtlas permutation sizes positive) (v : V) :
    ExactPermutationPeriod permutation v (sizes (atlas.labels.forward v).fst) := by
  refine ⟨positive _, ?_, ?_⟩
  · apply label_iso_injective atlas.labels
    rw [cycle_atlas_power_commutes]
    exact cyclic_atlas_returns sizes positive (atlas.labels.forward v).fst (atlas.labels.forward v).snd
  · intro n nonzero before same
    have canonical := (cycle_atlas_power_commutes atlas n v).symm.trans (congrArg atlas.labels.forward same)
    exact cyclic_atlas_no_earlier_return sizes positive (atlas.labels.forward v).fst (atlas.labels.forward v).snd
      n nonzero before canonical

def cycleAtlasOrbitIndexLabels {permutation : LabelIso V V} {sizes : I → Nat} {positive : ∀ i, 0 < sizes i}
    (atlas : PermutationCycleAtlas permutation sizes positive) : LabelIso (PermutationOrbit permutation) I :=
  (permutationOrbitRelabelLabels atlas.labels permutation (cyclicAtlasPermutation sizes positive) atlas.commutes).trans
    (cyclicAtlasOrbitIndexLabels sizes positive)

/-- The occupied original cycles are indexed by exactly the return
cycles, rather than by extra region-position copies. -/
def orbitReturnCycleIndexLabels {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) {sizes : I → Nat} {positive : ∀ i, 0 < sizes i}
    (atlas : PermutationCycleAtlas (orbitAssignedReturn assignment) sizes positive) :
    LabelIso (PermutationOrbit permutation) I :=
  (orbitReturnCycleLabels assignment (fun v => ⟨_, cycle_atlas_exact_period atlas v⟩)).symm.trans
    (cycleAtlasOrbitIndexLabels atlas)

theorem orbit_return_cycle_index_on_region {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) {sizes : I → Nat} {positive : ∀ i, 0 < sizes i}
    (atlas : PermutationCycleAtlas (orbitAssignedReturn assignment) sizes positive) (v : OrbitAssignedRegion assignment 0) :
    (orbitReturnCycleIndexLabels assignment atlas).forward (permutationOrbitOf permutation v.val) =
      (atlas.labels.forward v).fst := by
  have representative : orbitZeroRepresentative assignment v.val = v := by
    apply Subtype.ext
    change (permutation.power (assignment.val v.val).val).backward v.val = v.val
    rw [v.property]
    rfl
  change (atlas.labels.forward (orbitZeroRepresentative assignment v.val)).fst = _
  rw [representative]

theorem orbit_return_cycle_exact_lengths {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) {sizes : I → Nat} {positive : ∀ i, 0 < sizes i}
    (atlas : PermutationCycleAtlas (orbitAssignedReturn assignment) sizes positive) (v : OrbitAssignedRegion assignment 0) :
    ExactPermutationPeriod permutation v.val
      ((length + 1) * sizes ((orbitReturnCycleIndexLabels assignment atlas).forward (permutationOrbitOf permutation v.val))) := by
  rw [orbit_return_cycle_index_on_region]
  exact orbit_return_period_lift assignment v _ (cycle_atlas_exact_period atlas v)

theorem orbit_return_cycle_count {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (vertices : FiniteListing V) (assignment : OrbitRegionAssignment permutation length anchor)
    {sizes : I → Nat} {positive : ∀ i, 0 < sizes i} (indices : FiniteListing I)
    (atlas : PermutationCycleAtlas (orbitAssignedReturn assignment) sizes positive) :
    finiteCardinality ⟨quotientListing vertices (permutationOrbitSetoid permutation)⟩ = indices.elements.length := by
  let labels := orbitReturnCycleIndexLabels assignment atlas
  exact (cardinality_bijection _ ⟨indices⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (cardinality_from_listing ⟨indices⟩ indices)

end ReducibleFlow.Formal

