module
public import FinitePiBoundary
public import IntegerSubsetGrouping
public import LabelIso
public import Init.GrindInstances.Ring.Fin

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

abbrev CyclePhases (length slots : Nat) := Fin (slots + 1) → Fin (length + 1)

def normalizeCyclePhases {length slots : Nat} (phases : CyclePhases length slots) :
    Fin slots → Fin (length + 1) := fun i => phases i.succ - phases 0

def anchoredCyclePhases {length slots : Nat} (phases : Fin slots → Fin (length + 1)) :
    CyclePhases length slots := Fin.cases 0 phases

theorem normalize_anchored_cycle_phases {length slots : Nat}
    (phases : Fin slots → Fin (length + 1)) :
    normalizeCyclePhases (anchoredCyclePhases phases) = phases := by
  funext i
  change phases i - 0 = phases i
  grind

def SameCyclePhaseRotation {length slots : Nat} (first second : CyclePhases length slots) : Prop :=
  ∃ shift : Fin (length + 1), ∀ i, second i = first i + shift

theorem cycle_phase_rotation_iff_normalized {length slots : Nat}
    (first second : CyclePhases length slots) :
    SameCyclePhaseRotation first second ↔ normalizeCyclePhases first = normalizeCyclePhases second := by
  constructor
  · rintro ⟨shift, rotates⟩
    funext i
    change first i.succ - first 0 = second i.succ - second 0
    rw [rotates i.succ, rotates 0]
    grind
  · intro same
    refine ⟨second 0 - first 0, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · grind
    · have relative := congrFun same j
      change first j.succ - first 0 = second j.succ - second 0 at relative
      grind

theorem cycle_phase_rotation_free {length slots : Nat} (phases : CyclePhases length slots)
    (shift : Fin (length + 1)) (fixed : ∀ i, phases i = phases i + shift) : shift = 0 := by
  have atFirst := fixed 0
  grind

def cyclePhaseRotationSetoid (length slots : Nat) : Setoid (CyclePhases length slots) where
  r := fun first second => normalizeCyclePhases first = normalizeCyclePhases second
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def CyclePhaseOrbit (length slots : Nat) := Quotient (cyclePhaseRotationSetoid length slots)

def cyclePhaseOrbitNormalize (length slots : Nat) :
    CyclePhaseOrbit length slots → (Fin slots → Fin (length + 1)) :=
  Quotient.lift normalizeCyclePhases (fun _ _ same => same)

def cyclePhaseOrbitAnchor {length slots : Nat} (phases : Fin slots → Fin (length + 1)) :
    CyclePhaseOrbit length slots := Quotient.mk _ (anchoredCyclePhases phases)

theorem cycle_phase_anchor_normalize {length slots : Nat} (orbit : CyclePhaseOrbit length slots) :
    cyclePhaseOrbitAnchor (cyclePhaseOrbitNormalize length slots orbit) = orbit := by
  induction orbit using Quotient.inductionOn with
  | h phases =>
    apply Quotient.sound
    exact normalize_anchored_cycle_phases (normalizeCyclePhases phases)

theorem cycle_phase_normalize_anchor {length slots : Nat} (phases : Fin slots → Fin (length + 1)) :
    cyclePhaseOrbitNormalize length slots (cyclePhaseOrbitAnchor phases) = phases :=
  normalize_anchored_cycle_phases phases

def cyclePhaseOrbitLabels (length slots : Nat) :
    LabelIso (CyclePhaseOrbit length slots) (Fin slots → Fin (length + 1)) where
  forward := cyclePhaseOrbitNormalize length slots
  backward := cyclePhaseOrbitAnchor
  left_inverse := cycle_phase_anchor_normalize
  right_inverse := cycle_phase_normalize_anchor

noncomputable def cyclePhasesListing (length slots : Nat) : FiniteListing (CyclePhases length slots) :=
  generalPiListing (finListing (slots + 1)) (fun _ => finListing (length + 1))

noncomputable def cyclePhaseOrbitListing (length slots : Nat) : FiniteListing (CyclePhaseOrbit length slots) :=
  quotientListing (cyclePhasesListing length slots) (cyclePhaseRotationSetoid length slots)

theorem cycle_phase_rotation_count (length slots : Nat) :
    finiteCardinality ⟨cyclePhaseOrbitListing length slots⟩ = (length + 1) ^ slots := by
  let normalized := generalPiListing (finListing slots) (fun _ => finListing (length + 1))
  let labels := cyclePhaseOrbitLabels length slots
  rw [cardinality_bijection _ ⟨normalized⟩ labels.forward labels.backward
    labels.left_inverse labels.right_inverse,
    cardinality_pi_general (finListing slots) (fun _ => ⟨finListing (length + 1)⟩)]
  have each : ∀ i : Fin slots, finiteCardinality ⟨finListing (length + 1)⟩ = length + 1 :=
    fun _ => (cardinality_from_listing _ (finListing (length + 1))).trans (by simp [finListing])
  rw [List.map_congr_left (fun i _ => each i), list_product_constant_nat]
  exact congrArg ((length + 1) ^ ·) (by simp [finListing])

end ReducibleFlow.Formal

