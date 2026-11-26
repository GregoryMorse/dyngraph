module
public import PermutationCycleAtlases
public import OrbitPhaseCounting
public import FunctionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem finite_residue_add (size : Nat) (positive : 0 < size) (a b : Nat) :
    finiteResidue size positive (a + b) = finiteResidue size positive a + finiteResidue size positive b := by
  apply Fin.ext
  exact Nat.add_mod a b size

theorem equivariant_position_power (permutation : LabelIso V V) (length : Nat)
    (position : V → Fin (length + 1))
    (next : ∀ v, position (permutation.forward v) = position v + 1) (n : Nat) (v : V) :
    position ((permutation.power n).forward v) = position v + finiteResidue (length + 1) (Nat.zero_lt_succ length) n := by
  induction n with
  | zero =>
    have zero : finiteResidue (length + 1) (Nat.zero_lt_succ length) 0 = 0 := Fin.ext rfl
    rw [label_power_zero_apply, zero, Fin.add_zero]
  | succ n ih =>
    have one : finiteResidue (length + 1) (Nat.zero_lt_succ length) 1 = 1 := rfl
    rw [label_power_succ_apply, next, ih, finite_residue_add, one]
    grind

def orbitCycleSizes {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) : Fin (slots + 1) → Nat :=
  fun i => (length + 1) * (sizes i + 1)

theorem orbit_cycle_sizes_positive {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (i : Fin (slots + 1)) : 0 < orbitCycleSizes length sizes i :=
  Nat.mul_pos (Nat.zero_lt_succ length) (Nat.zero_lt_succ (sizes i))

abbrev OrbitCycleVertex {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  CyclicAtlasVertex (orbitCycleSizes length sizes)

def orbitCyclePermutation {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    LabelIso (OrbitCycleVertex length sizes) (OrbitCycleVertex length sizes) :=
  cyclicAtlasPermutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes)

def orbitCycleOrigin {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) (i : Fin (slots + 1)) :
    OrbitCycleVertex length sizes :=
  cyclicAtlasOrigin (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes) i

/-- Normalization singles out the region containing a fixed vertex of
the first occupied cycle. Apart from that anchor, positions are chosen
only by actual covariance under the given permutation. -/
def CyclicOrbitAssignment {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :=
  {position : OrbitCycleVertex length sizes → Fin (length + 1) //
    (∀ v, position ((orbitCyclePermutation length sizes).forward v) = position v + 1) ∧
      position (orbitCycleOrigin length sizes 0) = 0}

theorem cyclic_assignment_position_formula {slots : Nat} {length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (v : OrbitCycleVertex length sizes) :
    assignment.val v = assignment.val (orbitCycleOrigin length sizes v.fst) +
      finiteResidue (length + 1) (Nat.zero_lt_succ length) v.snd.val := by
  have transported := equivariant_position_power (orbitCyclePermutation length sizes) length assignment.val
    assignment.property.1 v.snd.val (orbitCycleOrigin length sizes v.fst)
  have fromOrigin := cyclic_atlas_from_origin (orbitCycleSizes length sizes)
    (orbit_cycle_sizes_positive length sizes) v.fst v.snd
  change ((orbitCyclePermutation length sizes).power v.snd.val).forward
    (orbitCycleOrigin length sizes v.fst) = v at fromOrigin
  rw [fromOrigin] at transported
  exact transported

theorem orbit_cycle_residue_next {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (v : OrbitCycleVertex length sizes) :
    finiteResidue (length + 1) (Nat.zero_lt_succ length)
      (((orbitCyclePermutation length sizes).forward v).snd.val) =
        finiteResidue (length + 1) (Nat.zero_lt_succ length) v.snd.val + 1 := by
  have divides : length + 1 ∣ orbitCycleSizes length sizes v.fst := ⟨sizes v.fst + 1, rfl⟩
  have reduced : finiteResidue (length + 1) (Nat.zero_lt_succ length)
      (((orbitCyclePermutation length sizes).forward v).snd.val) =
        finiteResidue (length + 1) (Nat.zero_lt_succ length) (v.snd.val + 1) := by
    apply Fin.ext
    change (((cyclicPermutation (orbitCycleSizes length sizes v.fst)
      (orbit_cycle_sizes_positive length sizes v.fst)).forward v.snd).val % (length + 1)) = _
    rw [cyclic_permutation_value, Nat.mod_mod_of_dvd _ divides]
    rfl
  have one : finiteResidue (length + 1) (Nat.zero_lt_succ length) 1 = 1 := rfl
  exact reduced.trans ((finite_residue_add _ _ v.snd.val 1).trans (congrArg (_ + ·) one))

def cyclicAssignmentFromPhases {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (phases : Fin slots → Fin (length + 1)) : CyclicOrbitAssignment length sizes := by
  refine ⟨fun v => anchoredCyclePhases phases v.fst +
    finiteResidue (length + 1) (Nat.zero_lt_succ length) v.snd.val, ?_, ?_⟩
  · intro v
    change anchoredCyclePhases phases v.fst +
      finiteResidue (length + 1) (Nat.zero_lt_succ length)
        (((orbitCyclePermutation length sizes).forward v).snd.val) = _
    rw [orbit_cycle_residue_next]
    grind
  · have zero : finiteResidue (length + 1) (Nat.zero_lt_succ length) 0 = 0 := Fin.ext rfl
    change (0 : Fin (length + 1)) + finiteResidue (length + 1) (Nat.zero_lt_succ length) 0 = 0
    rw [zero, Fin.add_zero]

def cyclicAssignmentPhases {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) : Fin slots → Fin (length + 1) :=
  fun i => assignment.val (orbitCycleOrigin length sizes i.succ)

theorem cyclic_assignment_phases_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (phases : Fin slots → Fin (length + 1)) :
    cyclicAssignmentPhases (cyclicAssignmentFromPhases (sizes := sizes) phases) = phases := by
  funext i
  have zero : finiteResidue (length + 1) (Nat.zero_lt_succ length) 0 = 0 := Fin.ext rfl
  change phases i + finiteResidue (length + 1) (Nat.zero_lt_succ length) 0 = phases i
  rw [zero, Fin.add_zero]

theorem cyclic_assignment_from_phases_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    cyclicAssignmentFromPhases (cyclicAssignmentPhases assignment) = assignment := by
  apply Subtype.ext
  funext v
  have origins : ∀ i, anchoredCyclePhases (cyclicAssignmentPhases assignment) i =
      assignment.val (orbitCycleOrigin length sizes i) := by
    intro i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact assignment.property.2.symm
  change anchoredCyclePhases (cyclicAssignmentPhases assignment) v.fst +
    finiteResidue (length + 1) (Nat.zero_lt_succ length) v.snd.val = assignment.val v
  rw [origins]
  exact (cyclic_assignment_position_formula assignment v).symm

def cyclicAssignmentPhaseLabels {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    LabelIso (CyclicOrbitAssignment length sizes) (Fin slots → Fin (length + 1)) where
  forward := cyclicAssignmentPhases
  backward := cyclicAssignmentFromPhases
  left_inverse := cyclic_assignment_from_phases_roundtrip
  right_inverse := cyclic_assignment_phases_roundtrip

noncomputable def orbitCycleVertexListing {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (OrbitCycleVertex length sizes) :=
  sigmaListing (finListing (slots + 1)) (fun i => finListing (orbitCycleSizes length sizes i))

noncomputable def cyclicOrbitAssignmentListing {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    FiniteListing (CyclicOrbitAssignment length sizes) :=
  subtypeListing (functionListing (orbitCycleVertexListing length sizes) (finListing (length + 1)) 0) _

theorem cyclic_orbit_assignment_count {slots : Nat} (length : Nat) (sizes : Fin (slots + 1) → Nat) :
    finiteCardinality ⟨cyclicOrbitAssignmentListing length sizes⟩ = (length + 1) ^ slots := by
  let labels := (cyclicAssignmentPhaseLabels length sizes).trans (cyclePhaseOrbitLabels length slots).symm
  exact (cardinality_bijection _ ⟨cyclePhaseOrbitListing length slots⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse).trans (cycle_phase_rotation_count length slots)

end ReducibleFlow.Formal

