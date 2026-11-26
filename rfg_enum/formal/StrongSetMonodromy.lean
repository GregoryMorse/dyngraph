module
public import StrongSetOrbitCharts

@[expose] public section

/-! Each ACTUAL strong block orbit is determined by one atom invariant
under its actual full-return permutation; BOTH maps and counts are proved. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev CyclicStrongSequence (returnMap : LabelIso V V) (loops : Bool) (period : Nat) (positive : 0 < period) :=
  {atoms : Fin period → StrongSetAtom V loops //
    (∀ k, k.val + 1 < period → atoms ((cyclicPermutation period positive).forward k) = atoms k) ∧
    (∀ k, k.val + 1 = period → atoms ((cyclicPermutation period positive).forward k) = strongSetTransportAtom returnMap (atoms k))}

abbrev StrongSetReturnFixed (returnMap : LabelIso V V) (loops : Bool) :=
  {atom : StrongSetAtom V loops // strongSetTransportAtom returnMap atom = atom}

theorem cyclic_strong_sequence_constant (returnMap : LabelIso V V) (loops : Bool) (period : Nat)
    (positive : 0 < period) (sequence : CyclicStrongSequence returnMap loops period positive) (k : Fin period) :
    sequence.val k = sequence.val ⟨0, positive⟩ := by
  have all : ∀ n, ∀ bound : n < period, sequence.val ⟨n, bound⟩ = sequence.val ⟨0, positive⟩ := by
    intro n
    induction n with
    | zero => intro bound; rfl
    | succ n ih =>
      intro bound
      let previous : Fin period := ⟨n, by omega⟩
      have next : (cyclicPermutation period positive).forward previous = (⟨n + 1, bound⟩ : Fin period) := by
        apply Fin.ext
        rw [cyclic_permutation_value, Nat.mod_eq_of_lt bound]
      have same := sequence.property.1 previous bound
      rw [next] at same
      exact same.trans (ih previous.isLt)
  exact all k.val k.isLt

theorem cyclic_strong_sequence_return_fixed (returnMap : LabelIso V V) (loops : Bool) (period : Nat)
    (positive : 0 < period) (sequence : CyclicStrongSequence returnMap loops period positive) :
    strongSetTransportAtom returnMap (sequence.val ⟨0, positive⟩) = sequence.val ⟨0, positive⟩ := by
  let last : Fin period := ⟨period - 1, by omega⟩
  have final : last.val + 1 = period := by dsimp [last]; omega
  have next : (cyclicPermutation period positive).forward last = (⟨0, positive⟩ : Fin period) := by
    apply Fin.ext
    rw [cyclic_permutation_value, final, Nat.mod_self]
  have wrap := sequence.property.2 last final
  rw [next, cyclic_strong_sequence_constant returnMap loops period positive sequence last] at wrap
  exact wrap.symm

def cyclicStrongSequenceLabels (returnMap : LabelIso V V) (loops : Bool) (period : Nat) (positive : 0 < period) :
    LabelIso (CyclicStrongSequence returnMap loops period positive) (StrongSetReturnFixed returnMap loops) where
  forward sequence := ⟨sequence.val ⟨0, positive⟩, cyclic_strong_sequence_return_fixed returnMap loops period positive sequence⟩
  backward atom := ⟨fun _ => atom.val, (fun _ _ => rfl), (fun _ _ => atom.property.symm)⟩
  left_inverse sequence := Subtype.ext (funext (fun k =>
    (cyclic_strong_sequence_constant returnMap loops period positive sequence k).symm))
  right_inverse _ := Subtype.ext rfl

noncomputable def strongSetOrbitToSequence (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) (family : StrongSetOrbitFamily vertices partition loops orbit) :
    CyclicStrongSequence (strongSetOrbitReturn vertices partition orbit) loops
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit) := by
  let sequence := fun k => strongSetTransportAtom (strongSetOrbitChart vertices partition orbit k).symm (family.val k)
  have back k : strongSetTransportAtom (strongSetOrbitChart vertices partition orbit k) (sequence k) = family.val k :=
    strong_set_transport_roundtrip (strongSetOrbitChart vertices partition orbit k).symm (family.val k)
  have step k : strongSetTransportAtom (strongSetOrbitPhysicalStep vertices partition orbit k) (family.val k) =
      family.val ((cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
        (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)).forward k) :=
    (strong_set_actual_orbit_step vertices partition loops orbit k (family.val k)).trans (family.property k)
  refine ⟨sequence, ?_, ?_⟩
  · intro k beforeLast
    let next := (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)).forward k
    apply strong_set_transport_injective (strongSetOrbitChart vertices partition orbit next)
    calc
      strongSetTransportAtom (strongSetOrbitChart vertices partition orbit next) (sequence next) = family.val next := back next
      _ = strongSetTransportAtom (strongSetOrbitPhysicalStep vertices partition orbit k) (family.val k) := (step k).symm
      _ = strongSetTransportAtom (strongSetOrbitPhysicalStep vertices partition orbit k)
          (strongSetTransportAtom (strongSetOrbitChart vertices partition orbit k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [strong_set_transport_comp, strong_set_orbit_chart_next vertices partition orbit k beforeLast]
  · intro k last
    let next := (cyclicPermutation (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)).forward k
    apply strong_set_transport_injective (strongSetOrbitChart vertices partition orbit next)
    calc
      strongSetTransportAtom (strongSetOrbitChart vertices partition orbit next) (sequence next) = family.val next := back next
      _ = strongSetTransportAtom (strongSetOrbitPhysicalStep vertices partition orbit k) (family.val k) := (step k).symm
      _ = strongSetTransportAtom (strongSetOrbitPhysicalStep vertices partition orbit k)
          (strongSetTransportAtom (strongSetOrbitChart vertices partition orbit k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [strong_set_transport_comp, strong_set_orbit_chart_wrap vertices partition orbit k last,
        ← strong_set_transport_comp]

noncomputable def strongSetOrbitFromSequence (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition)
    (sequence : CyclicStrongSequence (strongSetOrbitReturn vertices partition orbit) loops
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)) :
    StrongSetOrbitFamily vertices partition loops orbit := by
  refine ⟨fun k => strongSetTransportAtom (strongSetOrbitChart vertices partition orbit k) (sequence.val k), ?_⟩
  intro k
  refine (strong_set_actual_orbit_step vertices partition loops orbit k
    (strongSetTransportAtom (strongSetOrbitChart vertices partition orbit k) (sequence.val k))).symm.trans ?_
  rw [strong_set_transport_comp]
  by_cases beforeLast : k.val + 1 < StrongSetBlockCyclePeriod vertices partition orbit
  · rw [strong_set_orbit_chart_next vertices partition orbit k beforeLast]
    exact congrArg _ (sequence.property.1 k beforeLast).symm
  · have last : k.val + 1 = StrongSetBlockCyclePeriod vertices partition orbit := by have bound := k.isLt; omega
    rw [strong_set_orbit_chart_wrap vertices partition orbit k last, ← strong_set_transport_comp]
    exact congrArg _ (sequence.property.2 k last).symm

theorem strong_set_orbit_sequence_roundtrip (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) (family : StrongSetOrbitFamily vertices partition loops orbit) :
    strongSetOrbitFromSequence vertices partition loops orbit (strongSetOrbitToSequence vertices partition loops orbit family) = family := by
  apply Subtype.ext
  funext k
  exact strong_set_transport_roundtrip (strongSetOrbitChart vertices partition orbit k).symm (family.val k)

theorem strong_set_sequence_orbit_roundtrip (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition)
    (sequence : CyclicStrongSequence (strongSetOrbitReturn vertices partition orbit) loops
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)) :
    strongSetOrbitToSequence vertices partition loops orbit (strongSetOrbitFromSequence vertices partition loops orbit sequence) = sequence := by
  apply Subtype.ext
  funext k
  exact strong_set_transport_roundtrip (strongSetOrbitChart vertices partition orbit k) (sequence.val k)

noncomputable def strongSetOrbitSequenceLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) :
    LabelIso (StrongSetOrbitFamily vertices partition loops orbit)
      (CyclicStrongSequence (strongSetOrbitReturn vertices partition orbit) loops
        (StrongSetBlockCyclePeriod vertices partition orbit)
        (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit)) where
  forward := strongSetOrbitToSequence vertices partition loops orbit
  backward := strongSetOrbitFromSequence vertices partition loops orbit
  left_inverse := strong_set_orbit_sequence_roundtrip vertices partition loops orbit
  right_inverse := strong_set_sequence_orbit_roundtrip vertices partition loops orbit

noncomputable def strongSetOrbitMonodromyLabels (vertices : FiniteListing V)
    {permutation : LabelIso V V} (partition : EquivariantSetPartition permutation) (loops : Bool)
    (orbit : StrongSetBlockOrbit partition) :
    LabelIso (StrongSetOrbitFamily vertices partition loops orbit)
      (StrongSetReturnFixed (strongSetOrbitReturn vertices partition orbit) loops) :=
  (strongSetOrbitSequenceLabels vertices partition loops orbit).trans
    (cyclicStrongSequenceLabels (strongSetOrbitReturn vertices partition orbit) loops
      (StrongSetBlockCyclePeriod vertices partition orbit)
      (finite_orbit_period_positive (quotientListing vertices partition.val) (equivariantPartitionBlockPermutation partition) orbit))

end ReducibleFlow.Formal

