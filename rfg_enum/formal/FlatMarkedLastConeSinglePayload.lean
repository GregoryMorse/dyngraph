module
public import FlatMarkedLastConeActualOnlyEntry

@[expose] public section

/-! Exact one-shell native payload of the ACTUAL retained recursive interpreter.
The code and assembled physical graph agree, not just an abstract shell model. -/
namespace ReducibleFlow.Formal
universe u
open Classical

noncomputable def flatMarkedSingleFramePortal {V : Type u} {vertices : FiniteListing V} {h : V}
    {k g c : Nat} (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c)) : V :=
  Classical.choose (flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: [c - 1]) allocation)

theorem flat_marked_single_frame_portal_tag {V : Type u} {vertices : FiniteListing V} {h : V}
    {k g c : Nat} (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c)) :
    ∀ v, allocation.tag v = some 0 ↔ v = flatMarkedSingleFramePortal allocation :=
  (Classical.choose_spec (flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: [c - 1]) allocation)).2.2

abbrev FlatMarkedSingleFramePayload {V : Type u} {vertices : FiniteListing V} {h : V} {k g c : Nat}
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c)) :=
  (core : FlatStrongGraph (FlatMarkedAllocationCore allocation.tag) (flatMarkedFrameEntry allocation)) ×
    FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag) (FlatMarkedAllocationLimbo allocation.tag)
      (FlatMarkedCorePool core (flatMarkedFrameEntry allocation))
      (flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation))

noncomputable def flatMarkedSingleFramePayloadShell {V : Type u} {vertices : FiniteListing V} {h : V} {k g c : Nat}
    {allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c)}
    (payload : FlatMarkedSingleFramePayload allocation) :
    FlatMarkedPhysicalFrameShell allocation (flat_marked_single_frame_portal_tag allocation) (flatMarkedFrameEntry allocation) :=
  (flatMarkedFactorToFixedShell payload.1
    (flatMarkedLastConeTerminalValid (subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))) payload.1) payload.2).val

public structure SingleFrameCodeView (V : Type u) (h : V) where
  Code : Type u
  assemble : Code → FlatStrongGraph V h

public def singleFrameActualView {V : Type u} {h : V} (model : FlatMarkedFrameInterpreter V h) : SingleFrameCodeView V h :=
  ⟨model.Code,model.assemble⟩

public noncomputable def singleFrameNativeView {V : Type u} {vertices : FiniteListing V} {h : V} {k g c : Nat}
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c)) : SingleFrameCodeView V h :=
  ⟨FlatMarkedSingleFramePayload allocation,fun payload => flatMarkedPhysicalFrameGraph vertices (flatMarkedSingleFramePayloadShell payload)⟩

public noncomputable def singleFrameChildView {V : Type u} {vertices : FiniteListing V} {h : V} {k g c : Nat}
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (child : FlatMarkedFrameInterpreter (FlatMarkedAllocationCore allocation.tag) (flatMarkedFrameEntry allocation)) :
    SingleFrameCodeView V h :=
  ⟨(core : child.Code) × FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
      (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble core) child.mark)
      (flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation)),
    fun payload => flatMarkedPhysicalFrameGraph vertices
      (flatMarkedFactorToFixedShell (child.assemble payload.1) (child.valid payload.1) payload.2).val⟩

public theorem singleFrameViewSame {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c)) :
    singleFrameActualView (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation) =
      singleFrameNativeView allocation := by
  let cores := subtypeListing vertices
    (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
  let entry := flatMarkedFrameEntry allocation
  let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g [c - 1] allocation
  have expanded := congrArg singleFrameActualView
    (flatMarkedRecursiveFrameInterpreter.eq_def [(k,g)] c vertices h allocation)
  have first : singleFrameActualView (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation) =
      singleFrameChildView allocation (flatMarkedRecursiveFrameInterpreter [] c cores entry tailAllocation) := expanded
  have child := congrArg (singleFrameChildView allocation)
    (flatMarkedRecursiveFrameInterpreter.eq_def [] c cores entry tailAllocation)
  exact first.trans child

public theorem singleFrameViewAssemblyTransport {V : Type u} {h : V}
    {first second : SingleFrameCodeView V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg SingleFrameCodeView.Code same) code) := by
  cases same
  rfl

public def singleFrameTypeLabels {A B : Type u} (same : A = B) : LabelIso A B where
  forward := Eq.mp same
  backward := Eq.mpr same
  left_inverse := by cases same; exact fun _ => rfl
  right_inverse := by cases same; exact fun _ => rfl

noncomputable def flatMarkedActualSingleFramePayloadLabels {V : Type u}
    (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c)) :
    LabelIso (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).Code
      (FlatMarkedSingleFramePayload allocation) :=
  let same := congrArg SingleFrameCodeView.Code (singleFrameViewSame vertices h k g c allocation)
  singleFrameTypeLabels same

theorem flat_marked_actual_single_frame_payload_WHOLE_physical_graph
    {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).Code) :
    (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices
        (flatMarkedSingleFramePayloadShell ((flatMarkedActualSingleFramePayloadLabels vertices h k g c allocation).forward code)) :=
  singleFrameViewAssemblyTransport (singleFrameViewSame vertices h k g c allocation) code

theorem flat_marked_actual_single_frame_return_only_entry_iff_payload_cone_sink
    {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).Code)
    (r : FlatMarkedAllocationCone allocation.tag) :
    (∀ b, ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val r.val b → b = h) ↔
      Sink (flatMarkedSingleFramePayloadShell
        ((flatMarkedActualSingleFramePayloadLabels vertices h k g c allocation).forward code)).cone.fst.val.val r := by
  rw [flat_marked_actual_single_frame_payload_WHOLE_physical_graph]
  exact flat_marked_physical_last_cone_return_only_entry_iff_sink _ r

theorem flat_marked_actual_single_frame_return_FULL_indegree_payload
    {V : Type u} (vertices : FiniteListing V) (h : V) (k g c : Nat)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [(k,g)] c))
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).Code)
    (r : FlatMarkedAllocationCone allocation.tag)
    (different : flatMarkedFramePortal allocation (flat_marked_single_frame_portal_tag allocation) ≠ r) :
    graphInDegree vertices ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val r.val =
      graphInDegree (subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1))
        (flatMarkedSingleFramePayloadShell
          ((flatMarkedActualSingleFramePayloadLabels vertices h k g c allocation).forward code)).cone.fst.val.val r := by
  rw [flat_marked_actual_single_frame_payload_WHOLE_physical_graph]
  exact flat_marked_physical_last_cone_return_FULL_indegree vertices _ r different

end ReducibleFlow.Formal

