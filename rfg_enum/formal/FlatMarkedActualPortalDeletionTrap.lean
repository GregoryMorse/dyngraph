module
public import FlatMarkedReachableDeletionTrap
public import FlatMarkedWholeProfileNativeCount

@[expose] public section

/-! Every later portal in the ACTUAL arbitrary recursive frame has a concrete
unsaved only-return predecessor. Its mark reachability excludes all upstream
escape rows, so deleting that portal cannot leave a Strong whole graph. -/
namespace ReducibleFlow.Formal
universe u

public theorem portalTrapAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

theorem flat_marked_actual_recursive_later_portal_reachable_deletion_trap
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (i : Nat) (bounded : i+1 < kg.length) (r : V) (tagged : allocation.tag r = some (3*(i+1)))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    FlatMarkedReachableDeletionTrap ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      h (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark r := by
  induction kg generalizing V i with
  | nil => simp only [List.length_nil] at bounded; omega
  | cons pair rest ih =>
    rcases pair with ⟨k,g⟩
    let groups := flatMarkedRootLabelGroups rest c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: groups) allocation
    let x := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cones := subtypeListing vertices (fun v => allocation.tag v = some 0 ∨ allocation.tag v = some 1)
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n+3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g groups allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((k,g)::rest) c vertices h allocation
    let codeTypes : (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).Code = Code :=
      congrArg FlatMarkedFrameInterpreter.Code expanded
    let parts : Code := Eq.mp codeTypes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble parts.1) (child.valid parts.1) parts.2).val
    have assembled := portalTrapAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    have marked := congrArg FlatMarkedFrameInterpreter.mark expanded
    change (flatMarkedRecursiveFrameInterpreter ((k,g)::rest) c vertices h allocation).mark = x at marked
    rw [assembled,marked]
    let iso := flatMarkedPhysicalFrameGraphIso shell
    have member : allocation.tag r = none ∨ ∃ n, allocation.tag r = some (n+3) := by
      right
      refine ⟨3*i,?_⟩
      simpa only [Nat.mul_add,Nat.mul_one] using tagged
    let point : FlatMarkedAllocationCore allocation.tag := ⟨r,member⟩
    cases i with
    | zero =>
      have childTag : tailAllocation.tag point = some 0 := by
        change (allocation.tag r).map (fun n => n-3) = some 0
        rw [tagged]; rfl
      have childPortal : ∀ p, tailAllocation.tag p = some 0 ↔ p = child.mark := by
        cases rest with
        | nil => simp only [List.length_cons,List.length_nil] at bounded; omega
        | cons next further => exact flat_marked_recursive_frame_first_portal cores entry next.1 next.2 c further tailAllocation
      have pointIsMark : point = child.mark := (childPortal point).mp childTag
      have trap := flat_marked_reachable_deletion_trap_graph_iso iso (.inr (.inr entry)) (.inl portal)
        (.inr (.inr child.mark)) (flat_marked_shell_next_focus_reachable_deletion_trap cones shell)
      change FlatMarkedReachableDeletionTrap (flatMarkedPhysicalFrameRelation shell) h x child.mark.val at trap
      have physical : child.mark.val = r := congrArg Subtype.val pointIsMark.symm
      rw [physical] at trap
      exact trap
    | succ i =>
      have childTag : tailAllocation.tag point = some (3*(i+1)) := by
        change (allocation.tag r).map (fun n => n-3) = some (3*(i+1))
        rw [tagged]
        simp only [Option.map_some]
        congr 1
      have childBound : i+1 < rest.length := by simp only [List.length_cons] at bounded; omega
      have trap := ih cores entry tailAllocation i childBound point childTag parts.1
      have upstream := flat_marked_upstream_shell_reachable_deletion_trap cones shell trap
      exact flat_marked_reachable_deletion_trap_graph_iso iso (.inr (.inr entry)) (.inl portal) (.inr (.inr point)) upstream

theorem flat_marked_actual_recursive_later_portal_deletion_not_Strong
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (i : Nat) (bounded : i+1 < kg.length) (r : V) (tagged : allocation.tag r = some (3*(i+1)))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    ¬ Strong (inducedRelation ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (fun v => v ≠ r)) := by
  have different : h ≠ r := by
    intro same
    have root := (allocation.entry h).mpr rfl
    have impossible := root.symm.trans ((congrArg allocation.tag same).trans tagged)
    cases impossible
  exact flat_marked_reachable_deletion_trap_not_Strong
    (flat_marked_actual_recursive_later_portal_reachable_deletion_trap kg c vertices h allocation i bounded r tagged code) different

end ReducibleFlow.Formal

