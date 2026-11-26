module
public import FlatMarkedActualChildAllocationRecovery

@[expose] public section

/-! Recursive code transfer between equal ACTUAL physical subtype predicates.
All tags are retained; graph relations and physical marks commute exactly. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem flat_marked_recursive_subtype_code_coordinates (kg : List (Nat × Nat)) (c : Nat)
    (vertices : FiniteListing V) (h : V) (P Q : V → Prop) (sourceRoot : P h) (targetRoot : Q h)
    (sourceAllocation : FlatMarkedRootAllocation (subtypeListing vertices P) ⟨h, sourceRoot⟩ (flatMarkedRootLabelGroups kg c))
    (targetAllocation : FlatMarkedRootAllocation (subtypeListing vertices Q) ⟨h, targetRoot⟩ (flatMarkedRootLabelGroups kg c))
    (same : P = Q)
    (tags : ∀ p : {v // P v}, ∀ q : {v // Q v}, p.val = q.val → sourceAllocation.tag p = targetAllocation.tag q)
    (code : (flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices P) ⟨h, sourceRoot⟩ sourceAllocation).Code) :
    ∃ translated : (flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices Q) ⟨h, targetRoot⟩ targetAllocation).Code,
      (flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices P) ⟨h, sourceRoot⟩ sourceAllocation).mark.val =
        (flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices Q) ⟨h, targetRoot⟩ targetAllocation).mark.val ∧
      ∀ a b : {v // P v}, ∀ a' b' : {v // Q v}, a.val = a'.val → b.val = b'.val →
        ((flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices P) ⟨h, sourceRoot⟩ sourceAllocation).assemble code).val a b =
        ((flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices Q) ⟨h, targetRoot⟩ targetAllocation).assemble translated).val a' b' := by
  cases same
  have allocationSame : sourceAllocation = targetAllocation := by
    apply flat_marked_root_allocation_ext
    funext p
    exact tags p p rfl
  cases allocationSame
  refine ⟨code, rfl, ?_⟩
  intro a b a' b' first second
  have firstEq : a = a' := Subtype.ext first
  have secondEq : b = b' := Subtype.ext second
  cases firstEq
  cases secondEq
  rfl

theorem flat_marked_actual_step_child_code_transfer (kg : List (Nat × Nat)) (c : Nat)
    (vertices : FiniteListing V) (E : V → V → Prop) (h x : V) (different : x ≠ h)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ (flatMarkedRootLabelGroups kg c))
    (code : (flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ tail).Code) :
    let parent := flatMarkedStepAllocation vertices E h x different (flatMarkedRootLabelGroups kg c) tail
    let coreVertices := subtypeListing vertices (fun v => parent.tag v = none ∨ ∃ n, parent.tag v = some (n + 3))
    let tailAllocation := flatMarkedIndependentFrameTailAllocation vertices h
      ((subtypeListing vertices (DominatorCone E h x)).elements.length - 1)
      (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements.length (flatMarkedRootLabelGroups kg c) parent
    let source := flatMarkedRecursiveFrameInterpreter kg c (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ tail
    let target := flatMarkedRecursiveFrameInterpreter kg c coreVertices (flatMarkedFrameEntry parent) tailAllocation
    ∃ translated : target.Code, source.mark.val = target.mark.val ∧
      ∀ a b : {v // DeletedSCC E x h v},
        (source.assemble code).val a b = (target.assemble translated).val
          ((flatMarkedActualStepChildLabels vertices E h x different (flatMarkedRootLabelGroups kg c) tail).forward a)
          ((flatMarkedActualStepChildLabels vertices E h x different (flatMarkedRootLabelGroups kg c) tail).forward b) := by
  dsimp only
  let parent := flatMarkedStepAllocation vertices E h x different (flatMarkedRootLabelGroups kg c) tail
  let frameTail := flatMarkedIndependentFrameTailAllocation vertices h
    ((subtypeListing vertices (DominatorCone E h x)).elements.length - 1)
    (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements.length (flatMarkedRootLabelGroups kg c) parent
  have tags : ∀ p : {v // DeletedSCC E x h v}, ∀ q : FlatMarkedAllocationCore parent.tag,
      p.val = q.val → tail.tag p = frameTail.tag q := by
    intro p q same
    let labels := flatMarkedActualStepChildLabels vertices E h x different (flatMarkedRootLabelGroups kg c) tail
    have point : labels.forward p = q := Subtype.ext same
    have recovered := flat_marked_actual_step_child_tail_tag vertices E h x different (flatMarkedRootLabelGroups kg c) tail p
    change frameTail.tag (labels.forward p) = tail.tag p at recovered
    rw [point] at recovered
    exact recovered.symm
  obtain ⟨translated, marks, cells⟩ := flat_marked_recursive_subtype_code_coordinates kg c vertices h
    (DeletedSCC E x h) (fun v => parent.tag v = none ∨ ∃ n, parent.tag v = some (n + 3))
    ⟨Ne.symm different, sameSCC_refl _ h⟩ ((parent.entry h).mpr rfl |> Or.inl) tail frameTail
    (flat_marked_actual_step_child_predicate vertices E h x different (flatMarkedRootLabelGroups kg c) tail).symm tags code
  exact ⟨translated, marks, fun a b => cells a b _ _ rfl rfl⟩

end ReducibleFlow.Formal

