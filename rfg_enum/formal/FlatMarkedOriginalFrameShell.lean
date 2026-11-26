module
public import FlatMarkedChildCodeCoordinates

@[expose] public section

/-! Original graph shell extraction onto the independent physical frame.
Carrier equalities are derived; every original edge is retained. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

def flatMarkedSubsetShellPhysical {C L P : V → Prop} : Sum {v // C v} (Sum {v // L v} {v // P v}) → V
  | .inl c => c.val
  | .inr (.inl l) => l.val
  | .inr (.inr p) => p.val

theorem flat_marked_subset_shell_coordinates (E : V → V → Prop)
    (C L P C' L' P' : V → Prop) (sameCone : C = C') (sameLimbo : L = L') (sameCore : P = P')
    (portal : {v // C v}) (entry focus : {v // P v})
    (portal' : {v // C' v}) (entry' focus' : {v // P' v})
    (portalSame : portal.val = portal'.val) (entrySame : entry.val = entry'.val) (focusSame : focus.val = focus'.val)
    (data : FlatMarkedShellData {v // C v} {v // L v} {v // P v} portal entry focus)
    (cells : ∀ a b, flatMarkedShellRelation data a b ↔ E (flatMarkedSubsetShellPhysical a) (flatMarkedSubsetShellPhysical b)) :
    ∃ transferred : FlatMarkedShellData {v // C' v} {v // L' v} {v // P' v} portal' entry' focus',
      ∀ a b, flatMarkedShellRelation transferred a b ↔ E (flatMarkedSubsetShellPhysical a) (flatMarkedSubsetShellPhysical b) := by
  cases sameCone
  cases sameLimbo
  cases sameCore
  have portalEq : portal = portal' := Subtype.ext portalSame
  have entryEq : entry = entry' := Subtype.ext entrySame
  have focusEq : focus = focus' := Subtype.ext focusSame
  cases portalEq
  cases entryEq
  cases focusEq
  exact ⟨data, cells⟩

theorem flat_marked_original_step_frame_shell (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩ groups)
    (next : FlatMarkedAllocationCore (flatMarkedStepAllocation vertices E h x focus.1 groups tail).tag)
    (nextPhysical : next.val = e) :
    let parent := flatMarkedStepAllocation vertices E h x focus.1 groups tail
    let firstPortal := flat_marked_step_allocation_first_portal vertices E h x focus.1 groups tail
    ∃ data : FlatMarkedPhysicalFrameShell parent firstPortal next,
      flatMarkedPhysicalFrameRelation data = E := by
  dsimp only
  let parent := flatMarkedStepAllocation vertices E h x focus.1 groups tail
  let firstPortal := flat_marked_step_allocation_first_portal vertices E h x focus.1 groups tail
  let cone := fun v => parent.tag v = some 0 ∨ parent.tag v = some 1
  let limbo := fun v => parent.tag v = some 2
  let core := fun v => parent.tag v = none ∨ ∃ n, parent.tag v = some (n + 3)
  have coneSame : DominatorCone E h x = cone := by
    funext v
    exact propext (flat_marked_actual_step_frame_regions E h x focus.1 tail.tag v).1.symm
  have limboSame : FlatMarkedLimboRegion E h x = limbo := by
    funext v
    exact propext (flat_marked_actual_step_frame_regions E h x focus.1 tail.tag v).2.1.symm
  have coreSame : DeletedSCC E x h = core :=
    (flat_marked_actual_step_child_predicate vertices E h x focus.1 groups tail).symm
  let original := flatMarkedActualShellData vertices strong flat loopless focus valid
  have cells : ∀ a b, flatMarkedShellRelation original a b ↔
      E (flatMarkedSubsetShellPhysical a) (flatMarkedSubsetShellPhysical b) := by
    intro a b
    have originalCells := flat_marked_actual_shell_all_cells vertices strong flat loopless focus valid a b
    rcases a with a | (a | a) <;> rcases b with b | (b | b) <;> exact originalCells
  obtain ⟨data, exactCells⟩ := flat_marked_subset_shell_coordinates E
    (DominatorCone E h x) (FlatMarkedLimboRegion E h x) (DeletedSCC E x h)
    cone limbo core coneSame limboSame coreSame
    ⟨x, dominator_cone_self E h x⟩ ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩
    ⟨e, cone_focus_root_scc strong flat focus⟩
    (flatMarkedFramePortal parent firstPortal) (flatMarkedFrameEntry parent) next
    rfl rfl nextPhysical.symm original cells
  refine ⟨data, ?_⟩
  funext a b
  apply propext
  let labels := flatMarkedAllocationShellLabels parent.tag
  have recovered := exactCells (labels.backward a) (labels.backward b)
  have physical : ∀ part, flatMarkedSubsetShellPhysical part = labels.forward part := by
    intro part
    rcases part with c | (l | p) <;> rfl
  rw [physical, physical, labels.right_inverse, labels.right_inverse] at recovered
  exact recovered

theorem flat_marked_original_step_frame_factor (vertices : FiniteListing V)
    {E : V → V → Prop} {h x e : V} (strong : Strong E)
    (flat : Acyclic (deleteVertex E h)) (loopless : Loopless E)
    (focus : ConeFocus E h x e) (valid : T1T2Collapse E e) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm focus.1, sameSCC_refl _ h⟩ groups)
    (next : FlatMarkedAllocationCore (flatMarkedStepAllocation vertices E h x focus.1 groups tail).tag)
    (nextPhysical : next.val = e)
    (child : FlatStrongGraph (FlatMarkedAllocationCore (flatMarkedStepAllocation vertices E h x focus.1 groups tail).tag)
      (flatMarkedFrameEntry (flatMarkedStepAllocation vertices E h x focus.1 groups tail)))
    (childCells : ∀ a b, child.val a b = E a.val b.val) :
    let parent := flatMarkedStepAllocation vertices E h x focus.1 groups tail
    let firstPortal := flat_marked_step_allocation_first_portal vertices E h x focus.1 groups tail
    ∃ childValid : T1T2Collapse child.val next,
      ∃ factor : FlatMarkedShellFactorCode (FlatMarkedAllocationCone parent.tag) (FlatMarkedAllocationLimbo parent.tag)
        (FlatMarkedCorePool child next) (flatMarkedFramePortal parent firstPortal),
        flatMarkedPhysicalFrameRelation (flatMarkedFactorToFixedShell child childValid factor).val = E := by
  dsimp only
  obtain ⟨data, same⟩ := flat_marked_original_step_frame_shell vertices strong flat loopless focus valid groups tail next nextPhysical
  have coreSame : data.core = child := by
    apply Subtype.ext
    funext a b
    have cells := flat_marked_physical_frame_all_cells data (.inr (.inr a)) (.inr (.inr b))
    rw [same] at cells
    change E a.val b.val ↔ data.core.val a b at cells
    exact (propext cells.symm).trans (childCells a b).symm
  have childValid : T1T2Collapse child.val next := by
    rw [← coreSame]
    exact data.nextValid
  let fixed := (⟨data, coreSame⟩ : FlatMarkedFixedCoreShell _ _ _ _ _ _ child)
  let factor := flatMarkedFixedShellToFactor child fixed
  refine ⟨childValid, factor, ?_⟩
  have recovered := flat_marked_fixed_shell_factor_fixed_shell child childValid fixed
  have shellRecovered := congrArg Subtype.val recovered
  exact (congrArg flatMarkedPhysicalFrameRelation shellRecovered).trans same

end ReducibleFlow.Formal

