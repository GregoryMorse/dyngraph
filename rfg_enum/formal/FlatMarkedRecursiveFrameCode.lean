module
public import FlatMarkedPhysicalFrameAssembly
public import FlatMarkedFixedCoreShellBijection

@[expose] public section

/-! The independent recursive code type and its proved assembly interpreter.
A code stores only a terminal graph and local factors, never an original graph
or an assumed assembly/inverse premise. Interpreter validity is proved below. -/
namespace ReducibleFlow.Formal
universe u

structure FlatMarkedFrameInterpreter (V : Type u) (h : V) where
  Code : Type u
  mark : V
  assemble : Code → FlatStrongGraph V h
  valid : ∀ code, T1T2Collapse (assemble code).val mark
  injective : ∀ first second, assemble first = assemble second → first = second

noncomputable def flatMarkedRecursiveFrameInterpreter (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c)) :
    FlatMarkedFrameInterpreter V h := by
  cases kg with
  | nil =>
    exact { Code := FlatStrongGraph V h
            mark := h
            assemble := fun graph => graph
            valid := fun graph => (finite_collapse_iff_hu vertices.elements vertices.complete
              (graph.property.1 h)).mpr (flat_root_hu graph.property.2.1)
            injective := fun _ _ same => same }
  | cons pair rest =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    change FlatMarkedRootAllocation vertices h (1 :: k :: g :: remaining) at allocation
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    let shell : Code → FlatMarkedPhysicalFrameShell allocation firstPortal child.mark := fun code =>
      (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val
    let assemble := fun code : Code => flatMarkedPhysicalFrameGraph vertices (shell code)
    refine { Code := Code
             mark := x
             assemble := assemble
             valid := fun code => flat_marked_physical_frame_portal_valid vertices (shell code)
             injective := ?_ }
    intro first second same
    have physicalSame : flatMarkedPhysicalFrameRelation (shell first) = flatMarkedPhysicalFrameRelation (shell second) :=
      congrArg Subtype.val same
    have shellSame := flat_marked_physical_frame_shell_injective (shell first) (shell second) physicalSame
    have coreSame : child.assemble first.1 = child.assemble second.1 := congrArg FlatMarkedShellData.core shellSame
    have childSame := child.injective first.1 second.1 coreSame
    rcases first with ⟨firstChild, firstFactor⟩
    rcases second with ⟨secondChild, secondFactor⟩
    change firstChild = secondChild at childSame
    cases childSame
    have fixedSame : flatMarkedFactorToFixedShell (child.assemble firstChild) (child.valid firstChild) firstFactor =
        flatMarkedFactorToFixedShell (child.assemble firstChild) (child.valid firstChild) secondFactor :=
      Subtype.ext shellSame
    have factorSame := congrArg (flatMarkedFixedShellToFactor (child.assemble firstChild)) fixedSame
    rw [flat_marked_factor_fixed_shell_factor, flat_marked_factor_fixed_shell_factor] at factorSame
    cases factorSame
    rfl
termination_by kg.length

theorem flat_marked_recursive_frame_whole_assembly (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    Strong ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val ∧
    Acyclic (deleteVertex ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h) ∧
    Loopless ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val ∧
    T1T2Collapse ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark := by
  let model := flatMarkedRecursiveFrameInterpreter kg c vertices h allocation
  exact ⟨(model.assemble code).property.1, (model.assemble code).property.2.1,
    (model.assemble code).property.2.2, model.valid code⟩

theorem flat_marked_recursive_frame_whole_code_injective (kg : List (Nat × Nat)) (c : Nat)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (first second : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code)
    (same : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble first =
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble second) : first = second :=
  (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).injective first second same

end ReducibleFlow.Formal

