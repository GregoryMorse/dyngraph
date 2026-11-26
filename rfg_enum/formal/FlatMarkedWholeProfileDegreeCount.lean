module
public import FlatMarkedRecursivePortalDegreeCount

@[expose] public section

/-! WHOLE original fixed-profile graph count refined by the actual marked
vertex's full outdegree. Both graph/frame maps and every physical label
allocation are retained; no independent grammar replaces original graphs. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem flat_marked_WHOLE_original_fixed_profile_degree_native_count (vertices : FiniteListing V)
    {h x : V} (different : x ≠ h) (k g c j : Nat) (rest : List (Nat × Nat))
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k, g) :: rest) c) :
    finiteCardinality ⟨subtypeListing (flatMarkedWholeProfileGraphListing vertices h x ((k, g) :: rest) c)
      (fun graph => selectionSize vertices.elements (fun v => graph.val.val x v) = j)⟩ =
      numericSequentialMultinomial (vertices.elements.length - 2) (flatMarkedLabelGroups ((k, g) :: rest) c) *
        flatMarkedRecursiveFirstDegreeNative k g rest c j := by
  let groups := flatMarkedLabelGroups ((k, g) :: rest) c
  let frames := flatMarkedPortalAllocationListing vertices different groups
  let codes := fun allocation : FlatMarkedPortalAllocation vertices h x groups =>
    subtypeListing (flatMarkedRecursiveCodeListing ((k, g) :: rest) c vertices h allocation.val)
      (fun code => selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).assemble code).val
          (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).mark v) = j)
  let Parts := (allocation : FlatMarkedPortalAllocation vertices h x groups) ×
    (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).Code
  let coarse := (flatMarkedWholeProfileCodeLabels vertices h x ((k, g) :: rest) c shape.2.1).trans
    (flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest)
  have markEq : ∀ allocation : FlatMarkedPortalAllocation vertices h x groups,
      (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).mark = x := by
    intro allocation
    have portal := flat_marked_recursive_frame_first_portal vertices h k g c rest allocation.val
    exact (allocation.property _).mp ((portal _).mpr rfl)
  let predicate := fun parts : Parts => selectionSize vertices.elements (fun v =>
    ((flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h parts.1.val).assemble parts.2).val
      (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h parts.1.val).mark v) = j
  let refined := markedSubtypeLabels coarse
    (fun graph => selectionSize vertices.elements (fun v => graph.val.val x v) = j) predicate
    (fun graph => by
      let parts : Parts := coarse.forward graph
      have same := congrArg Subtype.val (coarse.left_inverse graph)
      change (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h parts.1.val).assemble parts.2 = graph.val at same
      change (selectionSize vertices.elements (fun v =>
        ((flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h parts.1.val).assemble parts.2).val
          (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h parts.1.val).mark v) = j) ↔ _
      rw [markEq parts.1, same])
  let regroup : LabelIso {parts : Parts // predicate parts}
      ((allocation : FlatMarkedPortalAllocation vertices h x groups) ×
        {code : (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).Code //
          selectionSize vertices.elements (fun v =>
            ((flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).assemble code).val
              (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).mark v) = j}) := {
    forward := fun parts => ⟨parts.val.1, ⟨parts.val.2, parts.property⟩⟩
    backward := fun parts => ⟨⟨parts.1, parts.2.val⟩, parts.2.property⟩
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl }
  let labels := refined.trans regroup
  rw [cardinality_bijection _ ⟨sigmaListing frames codes⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_sigma frames (fun allocation => ⟨codes allocation⟩)]
  have constant : (frames.elements.map (fun allocation => finiteCardinality ⟨codes allocation⟩)).sum =
      (frames.elements.map (fun _ => flatMarkedRecursiveFirstDegreeNative k g rest c j)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allocation _
    exact flat_marked_recursive_actual_degree_whole_fiber k g rest c j shape.2.1 vertices h allocation.val ⟨codes allocation⟩
  have budget : groups.sum = (selfcoreChainOrdinaryListing vertices h x).elements.length :=
    (flat_marked_label_groups_budget vertices.elements.length ((k, g) :: rest) c shape).trans
      (flat_marked_ordinary_label_population vertices different).symm
  rw [constant, sum_map_constant, ← cardinality_from_listing ⟨frames⟩ frames,
    flat_marked_portal_allocation_multinomial_count vertices different groups budget,
    flat_marked_ordinary_label_population vertices different]

end ReducibleFlow.Formal

