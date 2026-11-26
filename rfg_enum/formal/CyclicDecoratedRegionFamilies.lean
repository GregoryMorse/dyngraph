module
public import CyclicRegionSequences
public import CyclicOrbitRegionCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

/-- All literal pointed regions, on their actual disjoint vertex fibers.
The only compatibility condition is covariance under one permutation step. -/
abbrev CyclicDecoratedRegionFamily {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :=
  {regions : (k : Fin (length + 1)) → PointedRegion (AssignmentRegion assignment k) //
    ∀ k, transportPointedRegion (assignmentRegionStep assignment k)
      (assignmentRegionListing assignment (k + 1)) (regions k) = regions (k + 1)}

noncomputable def cyclicRegionFamilyToSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (family : CyclicDecoratedRegionFamily assignment) :
    CyclicRegionSequence (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment) length := by
  let sequence := fun k => transportPointedRegion (assignmentRegionChart assignment k).symm
    (assignmentZeroRegionListing assignment) (family.val k)
  have back (k : Fin (length + 1)) :
      transportPointedRegion (assignmentRegionChart assignment k) (assignmentRegionListing assignment k)
        (sequence k) = family.val k :=
    transport_pointed_region_roundtrip (assignmentRegionChart assignment k).symm
      (assignmentRegionListing assignment k) (assignmentZeroRegionListing assignment) (family.val k)
  refine ⟨sequence, ?_, ?_⟩
  · intro k beforeLast
    apply transport_pointed_region_injective (assignmentRegionChart assignment (k + 1))
      (assignmentZeroRegionListing assignment) (assignmentRegionListing assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = transportPointedRegion (assignmentRegionStep assignment k)
          (assignmentRegionListing assignment (k + 1)) (family.val k) := (family.property k).symm
      _ = transportPointedRegion (assignmentRegionStep assignment k)
          (assignmentRegionListing assignment (k + 1))
          (transportPointedRegion (assignmentRegionChart assignment k)
            (assignmentRegionListing assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [transport_pointed_region_comp, assignment_region_chart_next assignment k beforeLast]
  · intro k last
    apply transport_pointed_region_injective (assignmentRegionChart assignment (k + 1))
      (assignmentZeroRegionListing assignment) (assignmentRegionListing assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = transportPointedRegion (assignmentRegionStep assignment k)
          (assignmentRegionListing assignment (k + 1)) (family.val k) := (family.property k).symm
      _ = transportPointedRegion (assignmentRegionStep assignment k)
          (assignmentRegionListing assignment (k + 1))
          (transportPointedRegion (assignmentRegionChart assignment k)
            (assignmentRegionListing assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [transport_pointed_region_comp, assignment_region_chart_wrap assignment k last,
        ← transport_pointed_region_comp (assignmentReturnPermutation assignment)
          (assignmentRegionChart assignment (k + 1)) (assignmentZeroRegionListing assignment)]

noncomputable def cyclicRegionFamilyFromSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes)
    (sequence : CyclicRegionSequence (assignmentZeroRegionListing assignment)
      (assignmentReturnPermutation assignment) length) : CyclicDecoratedRegionFamily assignment := by
  refine ⟨fun k => transportPointedRegion (assignmentRegionChart assignment k)
    (assignmentRegionListing assignment k) (sequence.val k), ?_⟩
  intro k
  rw [transport_pointed_region_comp]
  by_cases beforeLast : k.val < length
  · rw [assignment_region_chart_next assignment k beforeLast]
    exact congrArg _ (sequence.property.1 k beforeLast).symm
  · have last : k.val = length := by have bound := k.isLt; omega
    rw [assignment_region_chart_wrap assignment k last,
      ← transport_pointed_region_comp (assignmentReturnPermutation assignment)
        (assignmentRegionChart assignment (k + 1)) (assignmentZeroRegionListing assignment)]
    exact congrArg _ (sequence.property.2 k last).symm

theorem cyclic_region_family_sequence_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (family : CyclicDecoratedRegionFamily assignment) :
    cyclicRegionFamilyFromSequence assignment (cyclicRegionFamilyToSequence assignment family) = family := by
  apply Subtype.ext
  funext k
  exact transport_pointed_region_roundtrip (assignmentRegionChart assignment k).symm
    (assignmentRegionListing assignment k) (assignmentZeroRegionListing assignment) (family.val k)

theorem cyclic_region_sequence_family_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes)
    (sequence : CyclicRegionSequence (assignmentZeroRegionListing assignment)
      (assignmentReturnPermutation assignment) length) :
    cyclicRegionFamilyToSequence assignment (cyclicRegionFamilyFromSequence assignment sequence) = sequence := by
  apply Subtype.ext
  funext k
  exact transport_pointed_region_roundtrip (assignmentRegionChart assignment k)
    (assignmentZeroRegionListing assignment) (assignmentRegionListing assignment k) (sequence.val k)

noncomputable def cyclicRegionFamilySequenceLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (CyclicDecoratedRegionFamily assignment)
      (CyclicRegionSequence (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment) length) where
  forward := cyclicRegionFamilyToSequence assignment
  backward := cyclicRegionFamilyFromSequence assignment
  left_inverse := cyclic_region_family_sequence_roundtrip assignment
  right_inverse := cyclic_region_sequence_family_roundtrip assignment

noncomputable def cyclicRegionFamilyLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) :
    LabelIso (CyclicDecoratedRegionFamily assignment) (PointedEquivariantRegion (assignmentReturnPermutation assignment)) :=
  (cyclicRegionFamilySequenceLabels assignment).trans
    (cyclicRegionSequenceLabels (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment) length)

end ReducibleFlow.Formal

