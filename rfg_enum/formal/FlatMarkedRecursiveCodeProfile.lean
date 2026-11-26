module
public import FlatMarkedActualProfileTransport

@[expose] public section

/-! Every independent recursive code assembles its exact complete ACTUAL
profile, including the positive terminal core population and full pool size. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem flat_marked_terminal_allocation_population (vertices : FiniteListing V) (h : V)
    (c : Nat) (positive : 0 < c) (allocation : FlatMarkedRootAllocation vertices h [c - 1]) :
    vertices.elements.length = c := by
  have predicates : (fun v => allocation.tag v = some 0) = (fun v => v ≠ h) := by
    funext v
    apply propext
    constructor
    · intro hit same
      have empty := (allocation.entry v).mpr same
      rw [hit] at empty
      cases empty
    · intro different
      cases hit : allocation.tag v with
      | none => exact False.elim (different ((allocation.entry v).mp hit))
      | some n =>
        have bounded := flat_marked_root_allocation_tag_bound vertices h [c - 1] allocation hit
        have zero : n = 0 := by simp only [List.length_cons, List.length_nil] at bounded; omega
        change some n = some 0
        exact congrArg some zero
  have count := allocation.population 0
  rw [predicates, ← selection_size_listing] at count
  change (allowedLoopListing vertices (fun v => v = h)).elements.length = c - 1 at count
  rw [allowed_one_length] at count
  have inhabited := finite_listing_positive vertices h
  omega

theorem flat_marked_recursive_code_actual_profile (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    FlatMarkedActualShellProfile V vertices h
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code)
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark c kg := by
  induction kg generalizing V with
  | nil =>
    have size := flat_marked_terminal_allocation_population vertices h c positive allocation
    have profile := FlatMarkedActualShellProfile.terminal vertices h
      ((flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).assemble code)
    rw [size] at profile
    have mark : (flatMarkedRecursiveFrameInterpreter [] c vertices h allocation).mark = h := by
      rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    rw [mark]
    exact profile
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    change FlatMarkedRootAllocation vertices h (1 :: k :: g :: remaining) at allocation
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (k :: g :: remaining) allocation
    let x : V := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h k g remaining allocation
    let child := flatMarkedRecursiveFrameInterpreter rest c cores entry tailAllocation
    let portal := flatMarkedFramePortal allocation firstPortal
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark) portal
    change FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k, g) :: rest) c) at allocation
    revert code
    rw [flatMarkedRecursiveFrameInterpreter.eq_def]
    intro code
    change Code at code
    let shell := (flatMarkedFactorToFixedShell (child.assemble code.1) (child.valid code.1) code.2).val
    have childProfile := ih cores entry tailAllocation code.1
    exact flat_marked_physical_frame_profile_step vertices shell childProfile

theorem flat_marked_recursive_code_exact_pool (kg : List (Nat × Nat)) (c : Nat) (positive : 0 < c)
    {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).Code) :
    flatMarkedPermittedPoolSize vertices
      ((flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).assemble code).val h
      (flatMarkedRecursiveFrameInterpreter kg c vertices h allocation).mark = c + (kg.map Prod.snd).sum :=
  flat_marked_actual_profile_pool_size
    (flat_marked_recursive_code_actual_profile kg c positive vertices h allocation code)

end ReducibleFlow.Formal

