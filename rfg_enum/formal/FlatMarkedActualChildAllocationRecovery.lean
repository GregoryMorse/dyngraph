module
public import FlatMarkedRecursiveCodeProfile

@[expose] public section

/-! Exact recovery of the actual child allocation from its parent shell frame.
Label transport is proved for all groups, and BOTH physical child maps are
explicit. This supplies the dependent child-coordinate bridge for extraction. -/
namespace ReducibleFlow.Formal
universe u
variable {V W : Type u}

noncomputable def flatMarkedRootAllocationPullback (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) {h : V} {j : W} (roots : labels.forward h = j) (groups : List Nat)
    (allocation : FlatMarkedRootAllocation target j groups) : FlatMarkedRootAllocation source h groups := by
  refine ⟨fun v => allocation.tag (labels.forward v), ?_, ?_⟩
  · intro v
    rw [allocation.entry, ← roots]
    exact ⟨label_iso_injective labels, congrArg labels.forward⟩
  · intro n
    have moved := selection_size_marked_relabel source target labels
      (fun v => allocation.tag (labels.forward v) = some n)
      (fun v => allocation.tag v = some n) (fun _ => Iff.rfl)
    exact moved.trans (allocation.population n)

noncomputable def flatMarkedActualStepChildLabels (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ groups) :
    LabelIso {v // DeletedSCC E x h v}
      (FlatMarkedAllocationCore (flatMarkedStepAllocation vertices E h x different groups tail).tag) := by
  let parent := flatMarkedStepAllocation vertices E h x different groups tail
  have regions : ∀ v, (parent.tag v = none ∨ ∃ n, parent.tag v = some (n + 3)) ↔ DeletedSCC E x h v :=
    fun v => (flat_marked_actual_step_frame_regions E h x different tail.tag v).2.2
  refine ⟨fun p => ⟨p.val, (regions p.val).mpr p.property⟩,
    fun p => ⟨p.val, (regions p.val).mp p.property⟩, fun _ => rfl, fun _ => rfl⟩

theorem flat_marked_actual_step_child_predicate (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ groups) :
    (fun v => (flatMarkedStepAllocation vertices E h x different groups tail).tag v = none ∨
      ∃ n, (flatMarkedStepAllocation vertices E h x different groups tail).tag v = some (n + 3)) = DeletedSCC E x h := by
  funext v
  exact propext (flat_marked_actual_step_frame_regions E h x different tail.tag v).2.2

theorem flat_marked_actual_step_child_tail_tag (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ groups) (p : {v // DeletedSCC E x h v}) :
    flatMarkedAllocationCoreTag (flatMarkedStepAllocation vertices E h x different groups tail).tag
      ((flatMarkedActualStepChildLabels vertices E h x different groups tail).forward p) = tail.tag p := by
  have physical := flat_marked_shell_physical_tag_on_parts E h x different tail.tag (.inr (.inr p))
  change flatMarkedShellPhysicalTag E h x different tail.tag p.val = (tail.tag p).map (fun n => n + 3) at physical
  change (flatMarkedShellPhysicalTag E h x different tail.tag p.val).map (fun n => n - 3) = tail.tag p
  rw [physical]
  cases hit : tail.tag p <;> simp

theorem flat_marked_actual_step_child_allocation_inverse (vertices : FiniteListing V)
    (E : V → V → Prop) (h x : V) (different : x ≠ h) (groups : List Nat)
    (tail : FlatMarkedRootAllocation (subtypeListing vertices (DeletedSCC E x h))
      ⟨h, Ne.symm different, sameSCC_refl _ h⟩ groups) :
    flatMarkedRootAllocationPullback
      (subtypeListing vertices (DeletedSCC E x h))
      (subtypeListing vertices (fun v =>
        (flatMarkedStepAllocation vertices E h x different groups tail).tag v = none ∨ ∃ n,
          (flatMarkedStepAllocation vertices E h x different groups tail).tag v = some (n + 3)))
      (flatMarkedActualStepChildLabels vertices E h x different groups tail)
      (h := ⟨h, Ne.symm different, sameSCC_refl _ h⟩)
      (j := flatMarkedFrameEntry (flatMarkedStepAllocation vertices E h x different groups tail)) rfl groups
      (flatMarkedIndependentFrameTailAllocation vertices h
        ((subtypeListing vertices (DominatorCone E h x)).elements.length - 1)
        (subtypeListing vertices (FlatMarkedLimboRegion E h x)).elements.length groups
        (flatMarkedStepAllocation vertices E h x different groups tail)) = tail := by
  apply flat_marked_root_allocation_ext
  funext p
  exact flat_marked_actual_step_child_tail_tag vertices E h x different groups tail p

end ReducibleFlow.Formal

