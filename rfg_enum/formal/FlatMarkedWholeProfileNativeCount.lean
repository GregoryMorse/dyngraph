module
public import FlatMarkedAllocationFrameCounting

@[expose] public section

/-! WHOLE original fixed-profile graph cardinality: exact literal multinomial
coefficient times the proved recursive native product. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}
open Classical

theorem flat_marked_recursive_frame_first_portal (vertices : FiniteListing V) (h : V)
    (k g c : Nat) (rest : List (Nat × Nat))
    (allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups ((k, g) :: rest) c)) :
    ∀ v, allocation.tag v = some 0 ↔ v = (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation).mark := by
  rw [flatMarkedRecursiveFrameInterpreter.eq_def ((k, g) :: rest) c vertices h allocation]
  exact (Classical.choose_spec (flat_marked_independent_allocation_singleton_portal vertices h
    (k :: g :: flatMarkedRootLabelGroups rest c) allocation)).2.2

noncomputable def flatMarkedWholeMarkedPortalCodeLabels (vertices : FiniteListing V) (h x : V)
    (k g c : Nat) (rest : List (Nat × Nat)) :
    LabelIso (FlatMarkedWholeMarkedCode vertices h x ((k, g) :: rest) c)
      ((allocation : FlatMarkedPortalAllocation vertices h x (flatMarkedLabelGroups ((k, g) :: rest) c)) ×
        (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h allocation.val).Code) where
  forward := fun code => ⟨⟨code.val.1, fun v => by
    have portal := flat_marked_recursive_frame_first_portal vertices h k g c rest code.val.1 v
    have mark := code.property
    change (flatMarkedRecursiveFrameInterpreter ((k, g) :: rest) c vertices h code.val.1).mark = x at mark
    rw [mark] at portal
    exact portal⟩, code.val.2⟩
  backward := fun code => ⟨⟨code.1.val, code.2⟩, by
    have portal := flat_marked_recursive_frame_first_portal vertices h k g c rest code.1.val
    exact (code.1.property _).mp ((portal _).mpr rfl)⟩
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

noncomputable def flatMarkedWholeProfileGraphListing (vertices : FiniteListing V) (h x : V)
    (kg : List (Nat × Nat)) (c : Nat) : FiniteListing (FlatMarkedWholeProfileGraph vertices h x kg c) :=
  subtypeListing (flatStrongGraphListing vertices h) (fun graph => FlatMarkedActualShellProfile V vertices h graph x c kg)

theorem flat_marked_whole_fixed_profile_native_count (vertices : FiniteListing V) {h x : V}
    (different : x ≠ h) (k g c : Nat) (rest : List (Nat × Nat))
    (shape : FlatMarkedLiteralShape vertices.elements.length ((k, g) :: rest) c) :
    finiteCardinality ⟨flatMarkedWholeProfileGraphListing vertices h x ((k, g) :: rest) c⟩ =
      numericSequentialMultinomial (vertices.elements.length - 2) (flatMarkedLabelGroups ((k, g) :: rest) c) *
        flatMarkedRecursiveNativeProduct ((k, g) :: rest) c := by
  let groups := flatMarkedLabelGroups ((k, g) :: rest) c
  let frames := flatMarkedPortalAllocationListing vertices different groups
  let codes := fun allocation : FlatMarkedPortalAllocation vertices h x groups =>
    flatMarkedRecursiveCodeListing ((k, g) :: rest) c vertices h allocation.val
  let labels := (flatMarkedWholeProfileCodeLabels vertices h x ((k, g) :: rest) c shape.2.1).trans
    (flatMarkedWholeMarkedPortalCodeLabels vertices h x k g c rest)
  rw [cardinality_bijection _ ⟨sigmaListing frames codes⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse,
    cardinality_sigma frames (fun allocation => ⟨codes allocation⟩)]
  have constant : (frames.elements.map (fun allocation => finiteCardinality ⟨codes allocation⟩)).sum =
      (frames.elements.map (fun _ => flatMarkedRecursiveNativeProduct ((k, g) :: rest) c)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allocation _
    exact flat_marked_recursive_native_whole_fiber ((k, g) :: rest) c shape.2.1 vertices h allocation.val ⟨codes allocation⟩
  have budget : groups.sum = (selfcoreChainOrdinaryListing vertices h x).elements.length :=
    (flat_marked_label_groups_budget vertices.elements.length ((k, g) :: rest) c shape).trans
      (flat_marked_ordinary_label_population vertices different).symm
  rw [constant, sum_map_constant, ← cardinality_from_listing ⟨frames⟩ frames,
    flat_marked_portal_allocation_multinomial_count vertices different groups budget,
    flat_marked_ordinary_label_population vertices different]

end ReducibleFlow.Formal

