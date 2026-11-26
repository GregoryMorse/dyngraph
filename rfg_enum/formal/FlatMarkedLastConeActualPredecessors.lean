module
public import FlatMarkedLastConeSingleSaved

@[expose] public section

/-! Every actual last-cone return predecessor is reached from the mark.
This derives the actual onlyR reach premise needed by return-save propagation. -/
namespace ReducibleFlow.Formal
universe u

public theorem portPrivate_FlatMarkedLastConeActualPredecessors_actualAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem actualNonemptyMarkTag (kg : List (Nat × Nat)) (c : Nat) {V : Type u}
    (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) (nonempty : kg ≠ []) :
    allocation.tag (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark = some 0 := by
  cases kg with
  | nil => exact False.elim (nonempty rfl)
  | cons pair rest =>
    rcases pair with ⟨k,g⟩
    have marked := congrArg (fun model : FlatMarkedFrameInterpreter V h => allocation.tag model.mark)
      (flatMarkedRecursiveFrameInterpreter.eq_def ((k,g) :: rest) c vertices h allocation)
    have chosen := flat_marked_independent_allocation_singleton_portal vertices h
      (k :: g :: flatMarkedRootLabelGroups rest c) allocation
    exact marked.trans (Classical.choose_spec chosen).2.1

public theorem actualConeInteriorPredecessorReach
    (kg : List (Nat × Nat)) (c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (i : Nat) (bounded : i < kg.length) (r : V) (tagged : allocation.tag r = some (3 * i + 1))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (a : V) (incoming : ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val a r) :
    a ≠ h ∧ Reach (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark a := by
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
    have assembled := portPrivate_FlatMarkedLastConeActualPredecessors_actualAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((k,g) :: rest) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    have marked := congrArg FlatMarkedFrameInterpreter.mark expanded
    change (flatMarkedRecursiveFrameInterpreter ((k,g) :: rest) c vertices h allocation).mark = x at marked
    rw [assembled] at incoming
    rw [assembled,marked]
    let iso := flatMarkedPhysicalFrameGraphIso shell
    let pre := iso.backward a
    have prePhysical : iso.forward pre = a := iso.right_inverse a
    cases i with
    | zero =>
      have interior : allocation.tag r = some 1 := by simpa only [Nat.mul_zero,Nat.zero_add] using tagged
      let point : FlatMarkedAllocationCone allocation.tag := ⟨r,Or.inr interior⟩
      have different : point ≠ portal := by
        intro same
        have hit := congrArg (fun v => allocation.tag v.val) same
        have root := (firstPortal x).mpr rfl
        rw [interior,root] at hit
        cases hit
      have edge : flatMarkedShellRelation shell pre (.inl point) :=
        (iso.edge_iff _ _).mpr (by rw [prePhysical]; exact incoming)
      rcases pre with p | (l | p)
      · have away : a ≠ h := by
          intro same
          have labels : iso.forward (.inl p) = iso.forward (.inr (.inr entry)) := prePhysical.trans same
          have impossible := iso_injective iso labels
          cases impossible
        have reached := (iso_reach_iff (iso.deleted (.inr (.inr entry)))).mp
          (flat_marked_shell_portal_reaches_cone cones shell p)
        exact ⟨away,prePhysical ▸ reached⟩
      · exact False.elim (different edge.1)
      · exact False.elim (different edge.1)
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
      have markZero := actualNonemptyMarkTag rest c cores entry tailAllocation
        (fun empty => by rw [empty,List.length_nil] at childBound; omega)
      have markDifferent : child.mark ≠ point := by
        intro same
        have hit := congrArg tailAllocation.tag same
        rw [markZero,childTagged] at hit
        have impossible := Option.some.inj hit
        omega
      have edge : flatMarkedShellRelation shell pre (.inr (.inr point)) :=
        (iso.edge_iff _ _).mpr (by rw [prePhysical]; exact incoming)
      rcases pre with p | (l | p)
      · exact False.elim (markDifferent edge.1.symm)
      · exact False.elim edge
      · have childReached := ih cores entry tailAllocation i childBound point childTagged parts.1 p edge
        have away : a ≠ h := by
          intro same
          exact childReached.1 (Subtype.ext (prePhysical.trans same))
        have reached := (iso_reach_iff (iso.deleted (.inr (.inr entry)))).mp
          ((flat_marked_shell_portal_core_reach_iff cones shell p childReached.1).mpr childReached.2)
        exact ⟨away,prePhysical ▸ reached⟩

theorem flat_marked_last_cone_actual_recursive_return_predecessors_mark_reach
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (a : V) (incoming : ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val a r) :
    a ≠ h ∧ Reach (deleteVertex ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val h)
      (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).mark a :=
  actualConeInteriorPredecessorReach (front ++ [(k,g)]) c vertices h allocation.val front.length
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) r allocation.property.2 code a incoming

theorem flat_marked_last_cone_actual_recursive_reachable_return_invariant
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (entryOnly : ∀ b, ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val r b → b = h) :
    FlatMarkedReachableConeReturn ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val h
      (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).mark r := by
  have markTag := actualNonemptyMarkTag (front ++ [(k,g)]) c vertices h allocation.val (by simp)
  have different : h ≠ r := by
    intro same
    have root := (allocation.val.entry h).mpr rfl
    have impossible := root.symm.trans ((congrArg allocation.val.tag same).trans allocation.property.2)
    cases impossible
  have markDifferent : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).mark ≠ r := by
    intro same
    have hit := markTag.symm.trans ((congrArg allocation.val.tag same).trans allocation.property.2)
    have value := Option.some.inj hit
    omega
  exact ⟨different,markDifferent,entryOnly,
    flat_marked_last_cone_actual_recursive_physical_return_mark_reach front k g c vertices h x r allocation code,
    fun a only => (flat_marked_last_cone_actual_recursive_return_predecessors_mark_reach front k g c vertices h x r
      allocation code a only.1.2.2).2⟩

theorem flat_marked_last_cone_actual_child_parent_factor_Strong_FULL_q
    (front : List (Nat × Nat)) (k g c : Nat) {V C L : Type u}
    (vertices : FiniteListing V) (cones : FiniteListing C) (limbos : FiniteListing L) (h x r : V)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c)
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).Code)
    (entryOnly : ∀ b, ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code).val r b → b = h)
    (portal : C)
    (factor : FlatMarkedShellFactorCode C L
      (FlatMarkedCorePool ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).assemble code)
        (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val).mark) portal) :
    let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
    let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
    (Strong (inducedRelation (flatMarkedShellRelation data) (fun v => v ≠ .inr (.inr r))) ↔
      Strong (inducedRelation (child.assemble code).val (fun v => v ≠ r))) ∧
    graphInDegree (sumListing cones (sumListing limbos vertices)) (flatMarkedShellRelation data) (.inr (.inr r)) =
      graphInDegree vertices (child.assemble code).val r := by
  let child := flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation.val
  let data := (flatMarkedFactorToFixedShell (child.assemble code) (child.valid code) factor).val
  have invariant := flat_marked_last_cone_actual_recursive_reachable_return_invariant front k g c vertices h x r allocation code entryOnly
  exact ⟨flat_marked_actual_upstream_shell_return_remaining_Strong_iff cones limbos vertices data invariant,
    flat_marked_actual_upstream_shell_return_FULL_indegree cones limbos vertices data invariant.markDifferent⟩

end ReducibleFlow.Formal

