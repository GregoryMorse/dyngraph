module
public import EquivariantOrbitRegionFamilies

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def relabelOrbitAssignment (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    {length : Nat} {anchor : V} {targetAnchor : W} (anchors : labels.forward anchor = targetAnchor)
    (assignment : OrbitRegionAssignment first length anchor) : OrbitRegionAssignment second length targetAnchor :=
  ⟨fun w => assignment.val (labels.backward w),
    (fun w => by
      change assignment.val (labels.backward (second.forward w)) = assignment.val (labels.backward w) + 1
      rw [conjugate_backward_commutes labels first second commutes, assignment.property.1]),
    (by
      change assignment.val (labels.backward targetAnchor) = 0
      rw [← anchors, labels.left_inverse]
      exact assignment.property.2)⟩

theorem relabel_orbit_assignment_roundtrip (labels : LabelIso V W)
    (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    {length : Nat} {anchor : V} {targetAnchor : W} (anchors : labels.forward anchor = targetAnchor)
    (assignment : OrbitRegionAssignment first length anchor) :
    relabelOrbitAssignment labels.symm second first (conjugate_backward_commutes labels first second commutes)
      (label_iso_backward_root labels anchors) (relabelOrbitAssignment labels first second commutes anchors assignment) =
        assignment := by
  apply Subtype.ext
  funext v
  change assignment.val (labels.backward (labels.forward v)) = assignment.val v
  rw [labels.left_inverse]

def orbitAssignmentLabels (labels : LabelIso V W) (first : LabelIso V V) (second : LabelIso W W)
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (length : Nat) {anchor : V} {targetAnchor : W} (anchors : labels.forward anchor = targetAnchor) :
    LabelIso (OrbitRegionAssignment first length anchor) (OrbitRegionAssignment second length targetAnchor) where
  forward := relabelOrbitAssignment labels first second commutes anchors
  backward := relabelOrbitAssignment labels.symm second first
    (conjugate_backward_commutes labels first second commutes) (label_iso_backward_root labels anchors)
  left_inverse := relabel_orbit_assignment_roundtrip labels first second commutes anchors
  right_inverse := by
    intro assignment
    apply Subtype.ext
    funext w
    change assignment.val (labels.forward (labels.backward w)) = assignment.val w
    rw [labels.right_inverse]

def orbitAssignmentFiberLabels (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v)
    (k : Fin (length + 1)) :
    LabelIso (OrbitAssignedRegion sourceAssignment k) (OrbitAssignedRegion targetAssignment k) where
  forward := fun v => ⟨labels.forward v.val, (positions v.val).trans v.property⟩
  backward := fun w => ⟨labels.backward w.val, (positions (labels.backward w.val)).symm.trans
    (by simpa only [labels.right_inverse] using w.property)⟩
  left_inverse := fun v => Subtype.ext (labels.left_inverse v.val)
  right_inverse := fun w => Subtype.ext (labels.right_inverse w.val)

theorem orbit_assignment_fiber_step_commutes (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v)
    (k : Fin (length + 1)) :
    (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k).trans
        (orbitAssignedStep targetAssignment k) =
      (orbitAssignedStep sourceAssignment k).trans
        (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions (k + 1)) := by
  apply label_iso_ext
  intro v
  apply Subtype.ext
  exact (commutes v.val).symm

noncomputable def relabelOrbitRegionFamily (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v)
    (family : EquivariantOrbitRegionFamily source sourceAssignment) :
    EquivariantOrbitRegionFamily target targetAssignment := by
  refine ⟨fun k => transportPointedRegion (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k)
    (orbitAssignedRegionListing target targetAssignment k) (family.val k), ?_⟩
  intro k
  rw [transport_pointed_region_comp, orbit_assignment_fiber_step_commutes labels commutes,
    ← transport_pointed_region_comp (orbitAssignedStep sourceAssignment k)
      (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions (k + 1))
      (orbitAssignedRegionListing source sourceAssignment (k + 1)), family.property k]

noncomputable def orbitRegionFamilyLabels (labels : LabelIso V W)
    (source : FiniteListing V) (target : FiniteListing W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v) :
    LabelIso (EquivariantOrbitRegionFamily source sourceAssignment)
      (EquivariantOrbitRegionFamily target targetAssignment) where
  forward := relabelOrbitRegionFamily labels source target commutes sourceAssignment targetAssignment positions
  backward := relabelOrbitRegionFamily labels.symm target source
    (conjugate_backward_commutes labels first second commutes) targetAssignment sourceAssignment
    (fun w => (positions (labels.backward w)).symm.trans (congrArg targetAssignment.val (labels.right_inverse w)))
  left_inverse := by
    intro family
    apply Subtype.ext
    funext k
    exact transport_pointed_region_roundtrip
      (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k)
      (orbitAssignedRegionListing source sourceAssignment k)
      (orbitAssignedRegionListing target targetAssignment k) (family.val k)
  right_inverse := by
    intro family
    apply Subtype.ext
    funext k
    exact transport_pointed_region_roundtrip
      (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k).symm
      (orbitAssignedRegionListing target targetAssignment k)
      (orbitAssignedRegionListing source sourceAssignment k) (family.val k)

end ReducibleFlow.Formal

