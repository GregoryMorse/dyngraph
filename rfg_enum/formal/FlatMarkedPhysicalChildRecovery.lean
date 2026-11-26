module
public import FlatMarkedRecursiveFrameCode
public import LevelOrbitGraphTransport

@[expose] public section

/-! Canonical physical focus and ACTUAL recovered child of independent frame
assembly. The child is identified by exact labels and every induced edge. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem flat_marked_physical_frame_actual_focus (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    ConeFocus (flatMarkedPhysicalFrameRelation data) h x focus.val := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  exact iso_cone_focus_forward (flatMarkedPhysicalFrameGraphIso data)
    (flat_marked_shell_actual_focus cones limbos data)

theorem flat_marked_physical_frame_global_next_valid (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    T1T2Collapse (flatMarkedPhysicalFrameRelation data) focus.val := by
  let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
  let limbos := subtypeListing vertices (fun v => allocation.tag v = some 2)
  let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  have hu := iso_hu (flatMarkedPhysicalFrameGraphIso data)
    (collapse_hu (flat_marked_shell_next_focus_valid cones limbos cores data))
  exact (finite_collapse_iff_hu vertices.elements vertices.complete
    ((flatMarkedPhysicalFrameGraph vertices data).property.1 focus.val)).mpr hu

noncomputable def flatMarkedPhysicalActualChildLabels {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    LabelIso (FlatMarkedAllocationCore allocation.tag)
      {v : V // DeletedSCC (flatMarkedPhysicalFrameRelation data) x h v} where
  forward := fun p => ⟨p.val, (flat_marked_physical_frame_core_region data p.val).mpr p.property⟩
  backward := fun p => ⟨p.val, (flat_marked_physical_frame_core_region data p.val).mp p.property⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def flatMarkedPhysicalActualChildGraphIso {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    GraphIso data.core.val
      (inducedRelation (flatMarkedPhysicalFrameRelation data)
        (DeletedSCC (flatMarkedPhysicalFrameRelation data) x h)) where
  forward := (flatMarkedPhysicalActualChildLabels data).forward
  backward := (flatMarkedPhysicalActualChildLabels data).backward
  left_inverse := (flatMarkedPhysicalActualChildLabels data).left_inverse
  right_inverse := (flatMarkedPhysicalActualChildLabels data).right_inverse
  edge_iff := by
    intro a b
    exact (flat_marked_physical_frame_all_cells data (.inr (.inr a)) (.inr (.inr b))).symm

theorem flat_marked_physical_actual_child_relation_inverse {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    transportedRelation (flatMarkedPhysicalActualChildLabels data) data.core.val =
      inducedRelation (flatMarkedPhysicalFrameRelation data)
        (DeletedSCC (flatMarkedPhysicalFrameRelation data) x h) := by
  let iso := flatMarkedPhysicalActualChildGraphIso data
  funext a b
  apply propext
  exact (iso.symm.edge_iff a b).symm

theorem flat_marked_physical_actual_child_entry_label {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    ((flatMarkedPhysicalActualChildLabels data).forward (flatMarkedFrameEntry allocation)).val = h := rfl

theorem flat_marked_physical_actual_child_focus_label {vertices : FiniteListing V} {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    ((flatMarkedPhysicalActualChildLabels data).forward focus).val = focus.val := rfl

theorem flat_marked_physical_actual_child_local_valid (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) :
    T1T2Collapse (inducedRelation (flatMarkedPhysicalFrameRelation data)
      (DeletedSCC (flatMarkedPhysicalFrameRelation data) x h))
      ((flatMarkedPhysicalActualChildLabels data).forward focus) := by
  let childVertices := subtypeListing vertices (DeletedSCC (flatMarkedPhysicalFrameRelation data) x h)
  let iso := flatMarkedPhysicalActualChildGraphIso data
  have strong := graph_iso_strong iso data.core.property.1
  have hu := iso_hu iso (collapse_hu data.nextValid)
  exact (finite_collapse_iff_hu childVertices.elements childVertices.complete
    (strong (iso.forward focus))).mpr hu

theorem flat_marked_physical_frame_focus_unique (vertices : FiniteListing V) {h x : V} {k g : Nat} {groups : List Nat}
    {allocation : FlatMarkedRootAllocation vertices h (1 :: k :: g :: groups)}
    {firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x} {focus : FlatMarkedAllocationCore allocation.tag}
    (data : FlatMarkedPhysicalFrameShell allocation firstPortal focus) {e : V}
    (actual : ConeFocus (flatMarkedPhysicalFrameRelation data) h x e) : e = focus.val :=
  cone_focus_unique actual (flat_marked_physical_frame_actual_focus vertices data)

end ReducibleFlow.Formal

