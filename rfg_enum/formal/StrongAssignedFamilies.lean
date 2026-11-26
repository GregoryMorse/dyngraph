module
public import CyclicAssignedStrongFamilies
public import OrbitRegionRelabeling

@[expose] public section

/-! Whole Strong graph data on actual assignment fibers, transported
through genuine cycle atlases with BOTH inverse maps. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

abbrev AssignedStrongFamily {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (loops : Bool) :=
  {atoms : (k : Fin (length + 1)) → StrongSetAtom (OrbitAssignedRegion assignment k) loops //
    ∀ k, strongSetTransportAtom (orbitAssignedStep assignment k) (atoms k) = atoms (k + 1)}

def relabelAssignedStrongFamily (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v)
    {loops : Bool} (family : AssignedStrongFamily sourceAssignment loops) : AssignedStrongFamily targetAssignment loops := by
  refine ⟨fun k => strongSetTransportAtom (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k)
    (family.val k), ?_⟩
  intro k
  rw [strong_set_transport_comp, orbit_assignment_fiber_step_commutes labels commutes,
    ← strong_set_transport_comp, family.property k]

def assignedStrongFamilyRelabelLabels (labels : LabelIso V W)
    {first : LabelIso V V} {second : LabelIso W W} {length : Nat} {anchor : V} {targetAnchor : W}
    (commutes : ∀ v, labels.forward (first.forward v) = second.forward (labels.forward v))
    (sourceAssignment : OrbitRegionAssignment first length anchor)
    (targetAssignment : OrbitRegionAssignment second length targetAnchor)
    (positions : ∀ v, targetAssignment.val (labels.forward v) = sourceAssignment.val v) (loops : Bool) :
    LabelIso (AssignedStrongFamily sourceAssignment loops) (AssignedStrongFamily targetAssignment loops) where
  forward := relabelAssignedStrongFamily labels commutes sourceAssignment targetAssignment positions
  backward := relabelAssignedStrongFamily labels.symm (conjugate_backward_commutes labels first second commutes)
    targetAssignment sourceAssignment (fun w => (positions (labels.backward w)).symm.trans
      (congrArg targetAssignment.val (labels.right_inverse w)))
  left_inverse family := Subtype.ext (funext (fun k => strong_set_transport_roundtrip
    (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k) (family.val k)))
  right_inverse family := Subtype.ext (funext (fun k => strong_set_transport_roundtrip
    (orbitAssignmentFiberLabels labels sourceAssignment targetAssignment positions k).symm (family.val k)))

noncomputable def assignedStrongFamilyListing (vertices : FiniteListing V)
    {permutation : LabelIso V V} {length : Nat} {anchor : V}
    (assignment : OrbitRegionAssignment permutation length anchor) (loops : Bool) :
    FiniteListing (AssignedStrongFamily assignment loops) :=
  subtypeListing (generalPiListing (finListing (length + 1))
    (fun k => strongSetAtomListing (orbitAssignedRegionListing vertices assignment k) loops)) _

noncomputable def atlasAssignedStrongLabels {slots : Nat}
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
    (loops : Bool) :
    LabelIso (AssignedStrongFamily assignment loops)
      (CyclicAssignedStrongFamily ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment) loops) :=
  assignedStrongFamilyRelabelLabels atlas.labels atlas.commutes assignment
    ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment)
    (fun v => congrArg assignment.val (atlas.labels.left_inverse v)) loops

theorem atlas_assigned_strong_family_count {slots : Nat} (vertices : FiniteListing V)
    (permutation : LabelIso V V) (length : Nat) (sizes : Fin (slots + 1) → Nat)
    (atlas : PermutationCycleAtlas permutation (orbitCycleSizes length sizes) (orbit_cycle_sizes_positive length sizes))
    (assignment : OrbitRegionAssignment permutation length (atlas.labels.backward (orbitCycleOrigin length sizes 0)))
    (loops : Bool) :
    finiteCardinality ⟨assignedStrongFamilyListing vertices assignment loops⟩ =
      finiteCardinality ⟨strongSetInvariantAtomListing (returnCycleVertexListing sizes) (returnCyclePermutation sizes) loops⟩ := by
  let labels := atlasAssignedStrongLabels permutation length sizes atlas assignment loops
  exact (cardinality_bijection _ ⟨cyclicAssignedStrongFamilyListing
    ((cycleAtlasAssignmentLabels permutation length sizes atlas).forward assignment) loops⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cyclic_assigned_strong_family_count _ loops)

end ReducibleFlow.Formal

