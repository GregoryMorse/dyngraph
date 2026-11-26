module
public import FlatMarkedLastConeActualCodeGetter

@[expose] public section

/-! Last-cone interior labels are reached from the ACTUAL recursive mark.
This excludes the physical return from every upstream permitted pool. -/
namespace ReducibleFlow.Formal
universe u

public theorem portPrivate_FlatMarkedLastConeActualReturnReach_actualAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem actualConeInteriorReach
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (i : Nat) (bounded : i < kg.length) (r : V) (tagged : allocation.tag r = some (3 * i + 1))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    Reach (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark r := by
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
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g groups allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((k,g) :: rest) c vertices h allocation
    let codeTypes : (flatMarkedRecursiveFrameInterpreter ((k,g) :: rest) c vertices h allocation).Code = Code :=
      congrArg FlatMarkedFrameInterpreter.Code expanded
    let parts : Code := Eq.mp codeTypes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble parts.1) (child.valid parts.1) parts.2).val
    have assembled := portPrivate_FlatMarkedLastConeActualReturnReach_actualAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((k,g) :: rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    have marked := congrArg FlatMarkedFrameInterpreter.mark expanded
    change (flatMarkedRecursiveFrameInterpreter ((k,g) :: rest) c vertices h allocation).mark = x at marked
    rw [assembled,marked]
    let iso := flatMarkedPhysicalFrameGraphIso shell
    cases i with
    | zero =>
      have interior : allocation.tag r = some 1 := by simpa only [Nat.mul_zero,Nat.zero_add] using tagged
      let point : FlatMarkedAllocationCone allocation.tag := ⟨r,Or.inr interior⟩
      exact (iso_reach_iff (iso.deleted (.inr (.inr entry)))).mp
        (flat_marked_shell_portal_reaches_cone cones shell point)
    | succ i =>
      have member : allocation.tag r = none ∨ ∃ n, allocation.tag r = some (n + 3) :=
        Or.inr ⟨3 * i + 1,by simpa only [Nat.mul_add,Nat.mul_one,Nat.add_assoc] using tagged⟩
      let point : FlatMarkedAllocationCore allocation.tag := ⟨r,member⟩
      have childTagged : tailAllocation.tag point = some (3 * i + 1) := by
        change (allocation.tag r).map (fun n => n - 3) = some (3 * i + 1)
        rw [tagged]
        simp only [Option.map_some]
        congr 1
      have childBound : i < rest.length := by simp only [List.length_cons] at bounded; omega
      have reached := ih cores entry tailAllocation i childBound point childTagged parts.1
      have away : point ≠ entry := by
        intro same
        have hit := congrArg tailAllocation.tag same
        have root := (tailAllocation.entry entry).mpr rfl
        rw [childTagged,root] at hit
        cases hit
      exact (iso_reach_iff (iso.deleted (.inr (.inr entry)))).mp
        ((flat_marked_shell_portal_core_reach_iff cones shell point away).mpr reached)

theorem flat_marked_last_cone_actual_recursive_physical_return_mark_reach
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code) :
    Reach (deleteVertex ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).mark r :=
  actualConeInteriorReach (front ++ [(k,g)]) c vertices h allocation.val front.length
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) r allocation.property.2 code

theorem flat_marked_last_cone_actual_child_parent_factor_return_excluded_and_only_entry_iff
    (front : List (Nat × Nat)) (k g c : Nat) {V C L : Type u}
    (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (portal : C)
    (factor : FlatMarkedShellFactorCode C L
      (FlatMarkedCorePool ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code)
        (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).mark) portal) :
    let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
    let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
    (¬ data.portalHits r ∧ ∀ l, ¬ data.limbo.snd.snd.val r l) ∧
      ((∀ b, flatMarkedShellRelation data (.inr (.inr r)) b → b = .inr (.inr h)) ↔
        ∀ b, (child.assemble code).val r b → b = h) := by
  let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
  let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
  have reached := flat_marked_last_cone_actual_recursive_physical_return_mark_reach front k g c vertices h x r allocation code
  have different : r ≠ h := by
    intro same
    have root := (allocation.val.entry h).mpr rfl
    have hit := allocation.property.2
    have impossible := root.symm.trans ((congrArg allocation.val.tag same).symm.trans hit)
    cases impossible
  have noPortal : ¬ data.portalHits r := by
    intro hit
    exact (data.portalSupported r hit).elim different (fun absent => absent reached)
  have noLimbo : ∀ l, ¬ data.limbo.snd.snd.val r l := by
    intro l hit
    exact (data.limboSupported r l hit).elim different (fun absent => absent reached)
  refine ⟨⟨noPortal,noLimbo⟩,?_,?_⟩
  · intro whole b edge
    exact Sum.inr.inj (Sum.inr.inj (whole (.inr (.inr b)) edge))
  · intro childOnly
    exact flat_marked_shell_return_only_entry data childOnly noPortal noLimbo

end ReducibleFlow.Formal

