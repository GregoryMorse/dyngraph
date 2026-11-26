module
public import StandaloneValidHeaderFMMMLastSharedShape

@[expose] public section

/-! In a multi-shell frame the first portal cannot shoot the reserved last-cone interior. -/
namespace ReducibleFlow.Formal
open Classical

public theorem multiLastInterpreterTransport {V : Type} {h : V} {first second : FlatMarkedFrameInterpreter V h}
    (same : first=second) (code : first.Code) :
    first.assemble code=second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

theorem flat_marked_actual_multi_last_return_first_mark_g_zero
    (a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat) {V : Type}
    (vertices : FiniteListing V) (h r : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (((a,b)::rest)++[(k,g)]) c))
    (tagged : allocation.tag r=some (3*((a,b)::rest).length+1))
    (code : (flatMarkedRecursiveFrameInterpreter (((a,b)::rest)++[(k,g)]) c vertices h allocation).Code) :
    ¬ ((flatMarkedRecursiveFrameInterpreter (((a,b)::rest)++[(k,g)]) c vertices h allocation).assemble code).val
      (flatMarkedRecursiveFrameInterpreter (((a,b)::rest)++[(k,g)]) c vertices h allocation).mark r := by
  let groups := flatMarkedRootLabelGroups (rest++[(k,g)]) c
  let chosen := flat_marked_independent_allocation_singleton_portal vertices h (a::b::groups) allocation
  let x := Classical.choose chosen
  have firstPortal : ∀ v, allocation.tag v=some 0 ↔ v=x := (Classical.choose_spec chosen).2.2
  let cores := subtypeListing vertices (fun v => allocation.tag v=none ∨ ∃ n, allocation.tag v=some (n+3))
  let entry := flatMarkedFrameEntry allocation
  let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h a b groups allocation
  let child := flatMarkedRecursiveFrameInterpreter (rest++[(k,g)]) c cores entry tailAllocation
  let portal := flatMarkedFramePortal allocation firstPortal
  have member : allocation.tag r=none ∨ ∃ n, allocation.tag r=some (n+3) :=
    Or.inr ⟨3*rest.length+1,by simpa only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_assoc] using tagged⟩
  let point : FlatMarkedAllocationCore allocation.tag := ⟨r,member⟩
  have childTag : tailAllocation.tag point=some (3*rest.length+1) := by
    change (allocation.tag r).map (fun n => n-3)=some (3*rest.length+1)
    rw [tagged]
    simp only [Option.map_some,List.length_cons]
    congr 1
  have markTag : tailAllocation.tag child.mark=some 0 := by
    cases rest with
    | nil => exact (flat_marked_recursive_frame_first_portal cores entry k g c [] tailAllocation _).mpr rfl
    | cons first more => exact (flat_marked_recursive_frame_first_portal cores entry first.1 first.2 c (more++[(k,g)]) tailAllocation _).mpr rfl
  have noFocus : point≠child.mark := by
    intro same
    have hit := congrArg tailAllocation.tag same
    rw [childTag,markTag] at hit
    have zero := Option.some.inj hit
    omega
  let Code := (childCode : child.Code) × FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
    (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
  let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((a,b)::(rest++[(k,g)])) c vertices h allocation
  let decoded : Code := Eq.mp (congrArg FlatMarkedFrameInterpreter.Code expanded) code
  let shell := (flatMarkedFactorToFixedShell (child.assemble decoded.1) (child.valid decoded.1) decoded.2).val
  have graphSame := multiLastInterpreterTransport expanded code
  change (flatMarkedRecursiveFrameInterpreter ((a,b)::(rest++[(k,g)])) c vertices h allocation).assemble code=
    flatMarkedPhysicalFrameGraph vertices shell at graphSame
  have mark : (flatMarkedRecursiveFrameInterpreter ((a,b)::(rest++[(k,g)])) c vertices h allocation).mark=x :=
    (firstPortal _).mp ((flat_marked_recursive_frame_first_portal vertices h a b c (rest++[(k,g)]) allocation _).mpr rfl)
  intro edge
  have originalEdge : ((flatMarkedRecursiveFrameInterpreter ((a,b)::(rest++[(k,g)])) c vertices h allocation).assemble code).val x r := by
    simpa only [List.cons_append,mark] using edge
  have physicalEdge : (flatMarkedPhysicalFrameGraph vertices shell).val x r :=
    Eq.mp (congrArg (fun E : FlatStrongGraph V h => E.val x r) graphSame) originalEdge
  have hit := (flat_marked_physical_frame_all_cells shell (.inl portal) (.inr (.inr point))).mp physicalEdge
  exact noFocus hit.1

theorem flat_marked_original_multi_last_return_profile_first_mark_g_zero
    {V : Type} (vertices : FiniteListing V) (h x r : V) (hx : x≠h) (hr : h≠r) (xr : x≠r)
    (a b : Nat) (rest : List (Nat × Nat)) (k g c : Nat) (positive : 0<c)
    (graph : {graph : FlatMarkedWholeProfileGraph vertices h x (((a,b)::rest)++[(k,g)]) c //
      FlatMarkedCanonicalLastConeReturnProfile vertices h x r ((a,b)::rest) k g c graph}) :
    ¬ graph.val.val.val x r := by
  have interior := flat_marked_actual_last_cone_return_tag_forces_interior_guard ((a,b)::rest) k g c vertices h r
    (flatMarkedWholeGraphToCode vertices h x (((a,b)::rest)++[(k,g)]) c graph.val).val.1 graph.property.1
  let labels := flatMarkedOriginalLastConeProfileLabels vertices h x r hx hr xr ((a,b)::rest) k g c positive interior
  let coordinates := labels.forward graph
  have assembled := flat_marked_original_last_cone_profile_labels_graph_preserved vertices h x r hx hr xr
    ((a,b)::rest) k g c positive interior graph
  have mark : (flatMarkedRecursiveFrameInterpreter (((a,b)::rest)++[(k,g)]) c vertices h coordinates.1.val).mark=x :=
    (coordinates.1.property.1 _).mp
      ((flat_marked_recursive_frame_first_portal vertices h a b c (rest++[(k,g)]) coordinates.1.val _).mpr rfl)
  have noEdge := flat_marked_actual_multi_last_return_first_mark_g_zero a b rest k g c vertices h r coordinates.1.val
    coordinates.1.property.2 coordinates.2.val
  intro edge
  apply noEdge
  rw [mark]
  have same := congrArg (fun E : FlatStrongGraph V h => E.val x r) assembled
  exact same.symm ▸ edge

end ReducibleFlow.Formal

