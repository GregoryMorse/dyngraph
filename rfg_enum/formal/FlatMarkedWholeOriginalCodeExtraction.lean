module
public import FlatMarkedOriginalFrameShell

@[expose] public section

/-! WHOLE arbitrary original-profile extraction into independent recursive
frame code, with exact original physical graph and mark roundtrip. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem flat_marked_whole_original_profile_code {vertices : FiniteListing V} {h x : V}
    {graph : FlatStrongGraph V h} {c : Nat} {kg : List (Nat × Nat)}
    (profile : FlatMarkedActualShellProfile V vertices h graph x c kg) :
    ∃ allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c),
      ∃ code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code,
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark = x ∧
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code = graph := by
  induction profile with
  | terminal vertices h graph =>
    let allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups [] vertices.elements.length) :=
      flatMarkedTerminalAllocation vertices h
    refine ⟨allocation, ?_⟩
    rw [flatMarkedRecursiveFrameInterpreter.eq_def [] vertices.elements.length vertices h allocation]
    exact ⟨graph, rfl, rfl⟩
  | @step U vertices h x e graph focus valid c kg rest ih =>
    obtain ⟨tail, sourceCode, sourceMark, sourceGraph⟩ := ih
    let remaining := flatMarkedRootLabelGroups kg c
    let k := (subtypeListing vertices (DominatorCone graph.val h x)).elements.length - 1
    let g := (subtypeListing vertices (FlatMarkedLimboRegion graph.val h x)).elements.length
    let parent : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k, g) :: kg) c) :=
      flatMarkedStepAllocation vertices graph.val h x focus.1 remaining tail
    let cores := subtypeListing vertices (fun v => parent.tag v = none ∨ ∃ n, parent.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry parent
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining parent
    let child := flatMarkedRecursiveFrameInterpreter kg c cores entry tailAllocation
    let labels := flatMarkedActualStepChildLabels vertices graph.val h x focus.1 remaining tail
    obtain ⟨childCode, markCells, graphCells⟩ := flat_marked_actual_step_child_code_transfer kg c vertices graph.val h x focus.1 tail sourceCode
    have nextPhysical : child.mark.val = e := markCells.symm.trans (congrArg Subtype.val sourceMark)
    have childCells : ∀ a b, (child.assemble childCode).val a b = graph.val a.val b.val := by
      intro a b
      have cell := graphCells (labels.backward a) (labels.backward b)
      rw [labels.right_inverse, labels.right_inverse, sourceGraph] at cell
      exact cell.symm
    obtain ⟨childValid, originalFactor, originalGraph⟩ := flat_marked_original_step_frame_factor vertices
      graph.property.1 graph.property.2.1 graph.property.2.2 focus valid remaining tail
      child.mark nextPhysical (child.assemble childCode) childCells
    let firstPortal := flat_marked_step_allocation_first_portal vertices graph.val h x focus.1 remaining tail
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) parent
    let selected : U := Classical.choose chosen
    have selectedSame : selected = x := (firstPortal selected).mp (Classical.choose_spec chosen).2.1
    have selectedPortal : ∀ v, parent.tag v = some 0 ↔ v = selected := (Classical.choose_spec chosen).2.2
    let portal := flatMarkedFramePortal parent selectedPortal
    have portalSame : portal = flatMarkedFramePortal parent firstPortal := Subtype.ext selectedSame
    have recovered : ∃ factor : FlatMarkedShellFactorCode (FlatMarkedAllocationCone parent.tag)
        (FlatMarkedAllocationLimbo parent.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal,
        transportedRelation (flatMarkedAllocationShellLabels parent.tag)
          (flatMarkedShellRelation (flatMarkedFactorToFixedShell (child.assemble childCode) (child.valid childCode) factor).val) = graph.val := by
      rw [portalSame]
      exact ⟨originalFactor, originalGraph⟩
    obtain ⟨factor, exactGraph⟩ := recovered
    refine ⟨parent, ?_⟩
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: kg) c vertices h parent]
    refine ⟨⟨childCode, factor⟩, selectedSame, ?_⟩
    apply Subtype.ext
    exact exactGraph

theorem flat_marked_whole_original_valid_mark_code (vertices : FiniteListing V) {h x : V}
    (graph : FlatStrongGraph V h) (different : x ≠ h) (valid : T1T2Collapse graph.val x) :
    ∃ c kg, ∃ allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c),
      ∃ code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code,
        FlatMarkedLiteralShape vertices.elements.length kg c ∧
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark = x ∧
        (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code = graph := by
  obtain ⟨c, kg, profile, shape, _⟩ := flat_marked_actual_complete_literal_shape vertices graph different valid
  obtain ⟨allocation, code, mark, same⟩ := flat_marked_whole_original_profile_code profile
  exact ⟨c, kg, allocation, code, shape, mark, same⟩

end ReducibleFlow.Formal

