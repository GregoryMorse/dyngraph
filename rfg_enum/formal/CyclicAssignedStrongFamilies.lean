module
public import StrongInvariantRelabeling
public import AssignmentRegionCharts

@[expose] public section

/-! The full unpointed Strong graph family on cyclic assignment fibers,
with literal loop flags, is bijective with actual return-invariant atoms. -/
namespace ReducibleFlow.Formal

abbrev CyclicAssignedStrongFamily {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :=
  {atoms : (k : Fin (length + 1)) → StrongSetAtom (AssignmentRegion assignment k) loops //
    ∀ k, strongSetTransportAtom (assignmentRegionStep assignment k) (atoms k) = atoms (k + 1)}

def cyclicAssignedStrongToSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) (family : CyclicAssignedStrongFamily assignment loops) :
    CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length) := by
  let sequence := fun k => strongSetTransportAtom (assignmentRegionChart assignment k).symm (family.val k)
  have back k : strongSetTransportAtom (assignmentRegionChart assignment k) (sequence k) = family.val k :=
    strong_set_transport_roundtrip (assignmentRegionChart assignment k).symm (family.val k)
  refine ⟨sequence, ?_, ?_⟩
  · intro k beforeLast
    apply strong_set_transport_injective (assignmentRegionChart assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = strongSetTransportAtom (assignmentRegionStep assignment k) (family.val k) := (family.property k).symm
      _ = strongSetTransportAtom (assignmentRegionStep assignment k)
          (strongSetTransportAtom (assignmentRegionChart assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [strong_set_transport_comp, assignment_region_chart_next assignment k (by omega)]
  · intro k last
    apply strong_set_transport_injective (assignmentRegionChart assignment (k + 1))
    calc
      _ = family.val (k + 1) := back (k + 1)
      _ = strongSetTransportAtom (assignmentRegionStep assignment k) (family.val k) := (family.property k).symm
      _ = strongSetTransportAtom (assignmentRegionStep assignment k)
          (strongSetTransportAtom (assignmentRegionChart assignment k) (sequence k)) := congrArg _ (back k).symm
      _ = _ := by rw [strong_set_transport_comp, assignment_region_chart_wrap assignment k (by omega),
        ← strong_set_transport_comp]

def cyclicAssignedStrongFromSequence {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool)
    (sequence : CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length)) :
    CyclicAssignedStrongFamily assignment loops := by
  refine ⟨fun k => strongSetTransportAtom (assignmentRegionChart assignment k) (sequence.val k), ?_⟩
  intro k
  rw [strong_set_transport_comp]
  by_cases beforeLast : k.val < length
  · rw [assignment_region_chart_next assignment k beforeLast]
    exact congrArg _ (sequence.property.1 k (by omega)).symm
  · have last : k.val = length := by have bound := k.isLt; omega
    rw [assignment_region_chart_wrap assignment k last, ← strong_set_transport_comp]
    exact congrArg _ (sequence.property.2 k (by omega)).symm

theorem cyclic_assigned_strong_family_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) (family : CyclicAssignedStrongFamily assignment loops) :
    cyclicAssignedStrongFromSequence assignment loops (cyclicAssignedStrongToSequence assignment loops family) = family := by
  apply Subtype.ext
  funext k
  exact strong_set_transport_roundtrip (assignmentRegionChart assignment k).symm (family.val k)

theorem cyclic_assigned_strong_sequence_roundtrip {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool)
    (sequence : CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length)) :
    cyclicAssignedStrongToSequence assignment loops (cyclicAssignedStrongFromSequence assignment loops sequence) = sequence := by
  apply Subtype.ext
  funext k
  exact strong_set_transport_roundtrip (assignmentRegionChart assignment k) (sequence.val k)

def cyclicAssignedStrongSequenceLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :
    LabelIso (CyclicAssignedStrongFamily assignment loops)
      (CyclicStrongSequence (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length)) where
  forward := cyclicAssignedStrongToSequence assignment loops
  backward := cyclicAssignedStrongFromSequence assignment loops
  left_inverse := cyclic_assigned_strong_family_roundtrip assignment loops
  right_inverse := cyclic_assigned_strong_sequence_roundtrip assignment loops

def cyclicAssignedStrongInvariantLabels {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :
    LabelIso (CyclicAssignedStrongFamily assignment loops)
      (StrongSetInvariantAtom (assignmentReturnPermutation assignment) loops) :=
  ((cyclicAssignedStrongSequenceLabels assignment loops).trans
    (cyclicStrongSequenceLabels (assignmentReturnPermutation assignment) loops (length + 1) (Nat.zero_lt_succ length))).trans
      (strongSetReturnInvariantLabels (assignmentReturnPermutation assignment) loops)

noncomputable def cyclicAssignedStrongFamilyListing {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) : FiniteListing (CyclicAssignedStrongFamily assignment loops) :=
  listingViaLabels (cyclicAssignedStrongInvariantLabels assignment loops)
    (strongSetInvariantAtomListing (assignmentZeroRegionListing assignment) (assignmentReturnPermutation assignment) loops)

theorem cyclic_assigned_strong_family_count {slots length : Nat} {sizes : Fin (slots + 1) → Nat}
    (assignment : CyclicOrbitAssignment length sizes) (loops : Bool) :
    finiteCardinality ⟨cyclicAssignedStrongFamilyListing assignment loops⟩ =
      finiteCardinality ⟨strongSetInvariantAtomListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes) loops⟩ := by
  let labels := cyclicAssignedStrongInvariantLabels assignment loops
  exact (cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
    (strong_invariant_count_relabel (assignmentZeroRegionListing assignment) (returnCycleVertexListing sizes)
      (assignmentBlockLabels assignment).symm (assignmentReturnPermutation assignment) (returnCyclePermutation sizes)
      (conjugate_backward_commutes (assignmentBlockLabels assignment) (returnCyclePermutation sizes)
        (assignmentReturnPermutation assignment) (assignment_block_return_commutes assignment)) loops)

end ReducibleFlow.Formal

