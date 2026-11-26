module
public import FlatMarkedLastConePhysicalFrame

@[expose] public section

/-! The retained last-shell code is extracted from the actual recursive code.
All retained original physical graph arcs agree in both directions. -/
namespace ReducibleFlow.Formal
universe u

noncomputable def flatMarkedLastConeActualCodeGetter
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c)) :
    (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).Code →
      (flatMarkedRecursiveFrameInterpreter [(k,g)] c
        (flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation).vertices
        (flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation).entry
        (flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation).allocation).Code := by
  cases front with
  | nil =>
    intro code
    rw [flatMarkedActualLastConePhysicalFrame.eq_def]
    exact code
  | cons pair rest =>
    rcases pair with ⟨a,b⟩
    simp only [List.cons_append] at *
    let groups := flatMarkedRootLabelGroups (rest ++ [(k,g)]) c
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h a b groups allocation
    intro code
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation] at code
    rw [flatMarkedActualLastConePhysicalFrame.eq_def]
    exact flatMarkedLastConeActualCodeGetter rest k g c cores entry tailAllocation code.1
termination_by front.length

public theorem lastConeAssemblyTransport {V : Type u} {h : V}
    {first second : FlatMarkedFrameInterpreter V h} (same : first = second) (code : first.Code) :
    first.assemble code = second.assemble (Eq.mp (congrArg FlatMarkedFrameInterpreter.Code same) code) := by
  cases same
  rfl

public theorem lastConeFrameCastArcs {V : Type u} {h : V} {tag : V → Option Nat}
    {front : List (Nat × Nat)} {k g c : Nat}
    (first second : FlatMarkedLastConePhysicalFrame h tag front k g c) (same : first = second)
    (E : V → V → Prop)
    (code : (flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).Code)
    (agrees : ∀ p q : second.Carrier, E (second.physical p) (second.physical q) ↔
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c second.vertices second.entry second.allocation).assemble code).val p q) :
    ∀ p q : first.Carrier, E (first.physical p) (first.physical q) ↔
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c first.vertices first.entry first.allocation).assemble
        (Eq.mpr (congrArg (fun frame : FlatMarkedLastConePhysicalFrame h tag front k g c =>
          (flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).Code) same) code)).val p q := by
  cases same
  exact agrees

theorem flat_marked_last_cone_actual_code_getter_WHOLE_physical_graph_arcs
    (front : List (Nat × Nat)) (k g c : Nat) {V : Type u} (vertices : FiniteListing V) (h : V)
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c))
    (code : (flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).Code) :
    let frame := flatMarkedActualLastConePhysicalFrame front k g c vertices h allocation
    let retained := flatMarkedLastConeActualCodeGetter front k g c vertices h allocation code
    ∀ p q : frame.Carrier,
      ((flatMarkedRecursiveFrameInterpreter (front ++ [(k,g)]) c vertices h allocation).assemble code).val
        (frame.physical p) (frame.physical q) ↔
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c frame.vertices frame.entry frame.allocation).assemble retained).val p q := by
  induction front generalizing V with
  | nil =>
    simp only [flatMarkedLastConeActualCodeGetter.eq_def [] k g c vertices h allocation]
    exact lastConeFrameCastArcs _ _ (flatMarkedActualLastConePhysicalFrame.eq_def [] k g c vertices h allocation)
      ((flatMarkedRecursiveFrameInterpreter [(k,g)] c vertices h allocation).assemble code).val code
      (fun _ _ => Iff.rfl)
  | cons pair rest ih =>
    rcases pair with ⟨a,b⟩
    simp only [List.cons_append] at *
    let groups := flatMarkedRootLabelGroups (rest ++ [(k,g)]) c
    let chosen := flat_marked_independent_allocation_singleton_portal vertices h (a :: b :: groups) allocation
    let x := Classical.choose chosen
    have firstPortal : ∀ v, allocation.tag v = some 0 ↔ v = x := (Classical.choose_spec chosen).2.2
    let cores := subtypeListing vertices
      (fun v => allocation.tag v = none ∨ ∃ n, allocation.tag v = some (n + 3))
    let entry := flatMarkedFrameEntry allocation
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h a b groups allocation
    let child := flatMarkedRecursiveFrameInterpreter (rest ++ [(k,g)]) c cores entry tailAllocation
    let Code := (childCode : child.Code) ×
      FlatMarkedShellFactorCode (FlatMarkedAllocationCone allocation.tag)
        (FlatMarkedAllocationLimbo allocation.tag) (FlatMarkedCorePool (child.assemble childCode) child.mark)
          (flatMarkedFramePortal allocation firstPortal)
    let expanded := flatMarkedRecursiveFrameInterpreter.eq_def ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation
    let codeTypes : (flatMarkedRecursiveFrameInterpreter ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation).Code = Code :=
      congrArg FlatMarkedFrameInterpreter.Code expanded
    let parts : Code := Eq.mp codeTypes code
    let shell := (flatMarkedFactorToFixedShell (child.assemble parts.1) (child.valid parts.1) parts.2).val
    have assembled := lastConeAssemblyTransport expanded code
    change (flatMarkedRecursiveFrameInterpreter ((a,b) :: (rest ++ [(k,g)])) c vertices h allocation).assemble code =
      flatMarkedPhysicalFrameGraph vertices shell at assembled
    rw [assembled]
    simp only [flatMarkedLastConeActualCodeGetter.eq_def ((a,b) :: rest) k g c vertices h allocation,id_eq]
    apply lastConeFrameCastArcs _ _
      (flatMarkedActualLastConePhysicalFrame.eq_def ((a,b) :: rest) k g c vertices h allocation)
      (flatMarkedPhysicalFrameGraph vertices shell).val
      (flatMarkedLastConeActualCodeGetter rest k g c cores entry tailAllocation parts.1)
    intro p q
    have cells := flat_marked_physical_frame_all_cells shell
      (.inr (.inr ((flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).physical p)))
      (.inr (.inr ((flatMarkedActualLastConePhysicalFrame rest k g c cores entry tailAllocation).physical q)))
    exact cells.trans (ih cores entry tailAllocation parts.1 p q)

end ReducibleFlow.Formal

