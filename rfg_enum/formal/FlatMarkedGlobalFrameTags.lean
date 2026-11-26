module
public import FlatMarkedWholeOriginalCodeExtraction

@[expose] public section

/-! GLOBAL frame tags are recovered from assembled graph and marked vertex,
including across distinct physical label frames and recursive core carriers. -/
namespace ReducibleFlow.Formal
universe u
variable {V W : Type u}
open Classical

theorem flat_marked_frame_core_tag_restore (tag : V → Option Nat) (p : FlatMarkedAllocationCore tag) :
    (flatMarkedAllocationCoreTag tag p).map (fun n => n + 3) = tag p.val := by
  rcases p.property with empty | ⟨n, high⟩
  · simp [flatMarkedAllocationCoreTag, empty]
  · simp [flatMarkedAllocationCoreTag, high]

theorem flat_marked_recursive_frame_tags_graph_iso (kg : List (Nat × Nat)) (c : Nat)
    {V W : Type u} (source : FiniteListing V) (target : FiniteListing W) (h : V) (j : W)
    (first : FlatMarkedRootAllocation source h (flatMarkedRootLabelGroups kg c))
    (second : FlatMarkedRootAllocation target j (flatMarkedRootLabelGroups kg c))
    (firstCode : (flatMarkedRecursiveFrameInterpreter kg c source h first).Code)
    (secondCode : (flatMarkedRecursiveFrameInterpreter kg c target j second).Code)
    (iso : GraphIso ((flatMarkedRecursiveFrameInterpreter kg c source h first).assemble firstCode).val
      ((flatMarkedRecursiveFrameInterpreter kg c target j second).assemble secondCode).val)
    (roots : iso.forward h = j)
    (marks : iso.forward (flatMarkedRecursiveFrameInterpreter kg c source h first).mark =
      (flatMarkedRecursiveFrameInterpreter kg c target j second).mark) :
    ∀ v, first.tag v = second.tag (iso.forward v) := by
  induction kg generalizing V W with
  | nil =>
    intro v
    by_cases root : v = h
    · have firstEmpty := (first.entry v).mpr root
      have secondEmpty := (second.entry (iso.forward v)).mpr ((congrArg iso.forward root).trans roots)
      exact firstEmpty.trans secondEmpty.symm
    · have targetNonroot : iso.forward v ≠ j := fun same => root (iso_injective iso (same.trans roots.symm))
      have firstZero : first.tag v = some 0 := by
        cases hit : first.tag v with
        | none => exact False.elim (root ((first.entry v).mp hit))
        | some n =>
          have bound := flat_marked_root_allocation_tag_bound source h _ first hit
          have zero : n = 0 := by simp only [flatMarkedRootLabelGroups, List.flatMap_nil, List.nil_append, List.length_cons, List.length_nil] at bound; omega
          exact congrArg some zero
      have secondZero : second.tag (iso.forward v) = some 0 := by
        cases hit : second.tag (iso.forward v) with
        | none => exact False.elim (targetNonroot ((second.entry (iso.forward v)).mp hit))
        | some n =>
          have bound := flat_marked_root_allocation_tag_bound target j _ second hit
          have zero : n = 0 := by simp only [flatMarkedRootLabelGroups, List.flatMap_nil, List.nil_append, List.length_cons, List.length_nil] at bound; omega
          exact congrArg some zero
      exact firstZero.trans secondZero.symm
  | cons pair rest ih =>
    rcases pair with ⟨k, g⟩
    let remaining := flatMarkedRootLabelGroups rest c
    let selectedA := flat_marked_independent_allocation_singleton_portal source h (k :: g :: remaining) first
    let selectedB := flat_marked_independent_allocation_singleton_portal target j (k :: g :: remaining) second
    let x := Classical.choose selectedA
    let y := Classical.choose selectedB
    have firstPortal : ∀ v, first.tag v = some 0 ↔ v = x := (Classical.choose_spec selectedA).2.2
    have secondPortal : ∀ v, second.tag v = some 0 ↔ v = y := (Classical.choose_spec selectedB).2.2
    let sourceCore := subtypeListing source (fun v => first.tag v = none ∨ ∃ n, first.tag v = some (n + 3))
    let targetCore := subtypeListing target (fun v => second.tag v = none ∨ ∃ n, second.tag v = some (n + 3))
    let firstTail := flatMarkedIndependentFrameTailAllocation source h k g remaining first
    let secondTail := flatMarkedIndependentFrameTailAllocation target j k g remaining second
    let childA := flatMarkedRecursiveFrameInterpreter rest c sourceCore (flatMarkedFrameEntry first) firstTail
    let childB := flatMarkedRecursiveFrameInterpreter rest c targetCore (flatMarkedFrameEntry second) secondTail
    revert firstCode secondCode
    rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c source h first,
      flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c target j second]
    intro firstCode secondCode iso roots marks
    let dataA := (flatMarkedFactorToFixedShell (childA.assemble firstCode.1) (childA.valid firstCode.1) firstCode.2).val
    let dataB := (flatMarkedFactorToFixedShell (childB.assemble secondCode.1) (childB.valid secondCode.1) secondCode.2).val
    change GraphIso (flatMarkedPhysicalFrameRelation dataA) (flatMarkedPhysicalFrameRelation dataB) at iso
    change iso.forward x = y at marks
    have coreMap : ∀ v, (second.tag (iso.forward v) = none ∨ ∃ n, second.tag (iso.forward v) = some (n + 3)) ↔
        first.tag v = none ∨ ∃ n, first.tag v = some (n + 3) := by
      intro v
      exact (flat_marked_physical_frame_core_region dataB (iso.forward v)).symm.trans
        ((flat_marked_graph_iso_deleted_core iso roots marks v).trans (flat_marked_physical_frame_core_region dataA v))
    let labels := markedSubtypeLabels
      (⟨iso.forward, iso.backward, iso.left_inverse, iso.right_inverse⟩ : LabelIso V W)
      (fun v => first.tag v = none ∨ ∃ n, first.tag v = some (n + 3))
      (fun v => second.tag v = none ∨ ∃ n, second.tag v = some (n + 3)) coreMap
    let childIso : GraphIso (childA.assemble firstCode.1).val (childB.assemble secondCode.1).val := {
      forward := labels.forward
      backward := labels.backward
      left_inverse := labels.left_inverse
      right_inverse := labels.right_inverse
      edge_iff := fun a b =>
        (flat_marked_physical_frame_all_cells dataA (.inr (.inr a)) (.inr (.inr b))).symm.trans
          ((iso.edge_iff a.val b.val).trans
            (flat_marked_physical_frame_all_cells dataB (.inr (.inr (labels.forward a))) (.inr (.inr (labels.forward b))))) }
    have childRoots : childIso.forward (flatMarkedFrameEntry first) = flatMarkedFrameEntry second := Subtype.ext roots
    have childFocus : iso.forward childA.mark.val = childB.mark.val := by
      have mapped := iso_cone_focus_forward iso (flat_marked_physical_frame_actual_focus source dataA)
      rw [roots, marks] at mapped
      exact cone_focus_unique mapped (flat_marked_physical_frame_actual_focus target dataB)
    have childMarks : childIso.forward childA.mark = childB.mark := Subtype.ext childFocus
    have childTags := ih sourceCore targetCore (flatMarkedFrameEntry first) (flatMarkedFrameEntry second)
      firstTail secondTail firstCode.1 secondCode.1 childIso childRoots childMarks
    have zeroMap : ∀ v, second.tag (iso.forward v) = some 0 ↔ first.tag v = some 0 := by
      intro v
      rw [secondPortal, firstPortal, ← marks]
      exact ⟨iso_injective iso, congrArg iso.forward⟩
    have coneMap : ∀ v, (second.tag (iso.forward v) = some 0 ∨ second.tag (iso.forward v) = some 1) ↔
        first.tag v = some 0 ∨ first.tag v = some 1 := by
      intro v
      have cones := (iso_dominates_iff iso (root := h) (x := x) (v := v)).symm
      rw [roots, marks] at cones
      exact (flat_marked_physical_frame_cone_region target dataB (iso.forward v)).symm.trans
        (cones.trans (flat_marked_physical_frame_cone_region source dataA v))
    have limboMap : ∀ v, second.tag (iso.forward v) = some 2 ↔ first.tag v = some 2 := by
      intro v
      have cones := (iso_dominates_iff iso (root := h) (x := x) (v := v)).symm
      rw [roots, marks] at cones
      have core := flat_marked_graph_iso_deleted_core iso roots marks v
      exact (flat_marked_physical_frame_limbo_region target dataB (iso.forward v)).symm.trans
        ((and_congr (not_congr cones) (not_congr core)).trans (flat_marked_physical_frame_limbo_region source dataA v))
    intro v
    cases hit : first.tag v with
    | none =>
      have root := (first.entry v).mp hit
      exact ((second.entry (iso.forward v)).mpr ((congrArg iso.forward root).trans roots)).symm
    | some n =>
      cases n with
      | zero => exact ((zeroMap v).mpr hit).symm
      | succ n => cases n with
        | zero =>
          obtain zero | one := (coneMap v).mpr (Or.inr hit)
          · have impossible := (zeroMap v).mp zero
            rw [hit] at impossible
            cases impossible
          · exact one.symm
        | succ n => cases n with
          | zero => exact ((limboMap v).mpr hit).symm
          | succ n =>
            let p : FlatMarkedAllocationCore first.tag := ⟨v, Or.inr ⟨n, hit⟩⟩
            have same := congrArg (fun value : Option Nat => value.map (fun i => i + 3)) (childTags p)
            change (flatMarkedAllocationCoreTag first.tag p).map (fun i => i + 3) =
              (flatMarkedAllocationCoreTag second.tag (labels.forward p)).map (fun i => i + 3) at same
            rw [flat_marked_frame_core_tag_restore, flat_marked_frame_core_tag_restore] at same
            exact hit.symm.trans same

end ReducibleFlow.Formal

