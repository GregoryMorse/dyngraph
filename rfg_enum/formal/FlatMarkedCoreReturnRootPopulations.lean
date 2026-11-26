module
public import FlatMarkedCoreReturnLabelFactor
public import FlatMarkedAllocationFrameCounting
public import TerminalRelabeling

@[expose] public section

/-! The physical three-role tag has EXACT original root-allocation populations.
The reserved return restores terminal c-1; native core c is unchanged. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public theorem fmmReturnPointSelectionSplit {V : Type u} (vertices : FiniteListing V) (r : V) (selected : V → Prop) :
    selectionSize vertices.elements selected = (if selected r then 1 else 0) +
      selectionSize (subtypeListing vertices (fun v => v ≠ r)).elements (fun v => selected v.val) := by
  let others := subtypeListing vertices (fun v => v ≠ r)
  let labels := splitRootLabels r
  have same := selection_size_marked_relabel vertices (optionListing others) labels selected
    (fun v => selected (labels.backward v)) (fun v => by rw [labels.left_inverse])
  exact same.trans (selection_size_option_split others (fun v => selected (labels.backward v)))

public theorem fmmReturnRootGroupsIncrement (kg : List (Nat × Nat)) (c : Nat) (core : 2 ≤ c) (n : Nat) :
    (flatMarkedRootLabelGroups kg c)[n]?.getD 0 =
      (if n = 3 * kg.length then 1 else 0) + (flatMarkedRootLabelGroups kg (c - 1))[n]?.getD 0 := by
  let parts := kg.flatMap (fun pair => [1, pair.1, pair.2])
  have length : parts.length = 3 * kg.length := by
    induction kg with
    | nil => rfl
    | cons pair rest ih =>
      change (1 :: pair.1 :: pair.2 :: rest.flatMap (fun pair => [1, pair.1, pair.2])).length = _
      simp only [List.length_cons]
      change (rest.flatMap (fun pair => [1, pair.1, pair.2])).length = 3 * rest.length at ih
      rw [ih]
      omega
  change (parts ++ [c - 1])[n]?.getD 0 = (if n = 3 * kg.length then 1 else 0) +
    (parts ++ [c - 1 - 1])[n]?.getD 0
  by_cases earlier : n < parts.length
  · rw [List.getElem?_append_left earlier, List.getElem?_append_left earlier]
    have notLast : n ≠ 3 * kg.length := by omega
    rw [ite_eq_right notLast, Nat.zero_add]
  · by_cases last : n = parts.length
    · rw [last, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [ite_eq_left length]
      omega
    · have late : parts.length < n := by omega
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have tail : n - parts.length ≠ 0 := by omega
      have get : ∀ value : Nat, ([value] : List Nat)[n - parts.length]? = none := by
        intro value
        cases index : n - parts.length with
        | zero => exact False.elim (tail index)
        | succ k => simp only [List.getElem?_cons_succ, List.getElem?_nil]
      rw [get, get]
      have notLast : n ≠ 3 * kg.length := by omega
      simp only [ite_eq_right notLast, Option.getD_none]

public theorem fmmReturnPhysicalTagReducedFrame {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (c : Nat)
    (code : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c))
    (v : {v // v ≠ r}) :
    flatMarkedCoreReturnPhysicalTag vertices h x r kg c code v.val =
      flatMarkedFrameRootTag ((flatMarkedCoreReturnLabelCodeFrameLabels vertices h x r hx hr xr
        (flatMarkedCoreReturnLabelGroups kg c)).forward code) v := by
  let reduced := subtypeListing vertices (fun v => v ≠ r)
  let entry : {v // v ≠ r} := ⟨h, hr⟩
  let mark : {v // v ≠ r} := ⟨x, xr⟩
  have rootEq : v = entry ↔ v.val = h := ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩
  have markEq : v = mark ↔ v.val = x := ⟨fun same => congrArg Subtype.val same, fun same => Subtype.ext same⟩
  by_cases root : v.val = h
  · have atEntry : v = entry := rootEq.mpr root
    simp [flatMarkedCoreReturnPhysicalTag, flatMarkedCoreReturnLabelCodeFrameLabels, flatMarkedFrameRootTag,
      flatMarkedLabelCodeToFrame, flatMarkedLabelFrameCodeLabels, entry, atEntry]
  · have awayEntry : v ≠ entry := fun same => root (rootEq.mp same)
    by_cases portal : v.val = x
    · have atMark : v = mark := markEq.mpr portal
      simp [flatMarkedCoreReturnPhysicalTag, flatMarkedCoreReturnLabelCodeFrameLabels, flatMarkedFrameRootTag,
        flatMarkedLabelCodeToFrame, flatMarkedLabelFrameCodeLabels, mark, hx, atMark]
    · have awayMark : v ≠ mark := fun same => portal (markEq.mp same)
      simp [flatMarkedCoreReturnPhysicalTag, flatMarkedCoreReturnLabelCodeFrameLabels, flatMarkedFrameRootTag,
        flatMarkedLabelCodeToFrame, flatMarkedLabelFrameCodeLabels, flatMarkedCoreReturnOrdinaryLabels, entry, mark, root, portal, v.property, awayEntry, awayMark]

theorem flat_marked_core_return_physical_tag_EXACT_original_populations {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c)
    (code : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c)) (n : Nat) :
    selectionSize vertices.elements (fun v => flatMarkedCoreReturnPhysicalTag vertices h x r kg c code v = some n) =
      (flatMarkedRootLabelGroups kg c)[n]?.getD 0 := by
  let reduced := subtypeListing vertices (fun v => v ≠ r)
  let entry : {v // v ≠ r} := ⟨h, hr⟩
  let mark : {v // v ≠ r} := ⟨x, xr⟩
  let frame := (flatMarkedCoreReturnLabelCodeFrameLabels vertices h x r hx hr xr (flatMarkedCoreReturnLabelGroups kg c)).forward code
  let allocation := flatMarkedFrameToPortalAllocation reduced entry mark (flatMarkedCoreReturnLabelGroups kg c) frame
  have smaller : 1 :: flatMarkedCoreReturnLabelGroups kg c = flatMarkedRootLabelGroups kg (c - 1) := by
    cases kg with
    | nil => exact False.elim (nonempty rfl)
    | cons pair rest => rw [flat_marked_root_label_groups_first_portal, flat_marked_core_return_label_groups_exact]
  have reducedPopulation : selectionSize reduced.elements (fun v => flatMarkedFrameRootTag frame v = some n) =
      (1 :: flatMarkedCoreReturnLabelGroups kg c)[n]?.getD 0 := allocation.val.population n
  rw [smaller] at reducedPopulation
  have pointwise : (fun v : {v // v ≠ r} => flatMarkedCoreReturnPhysicalTag vertices h x r kg c code v.val = some n) =
      (fun v => flatMarkedFrameRootTag frame v = some n) := by
    funext v
    exact congrArg (fun value => value = some n) (fmmReturnPhysicalTagReducedFrame vertices h x r hx hr xr kg c code v)
  have selected := fmmReturnPointSelectionSplit vertices r (fun v => flatMarkedCoreReturnPhysicalTag vertices h x r kg c code v = some n)
  rw [pointwise, reducedPopulation,
    (flat_marked_core_return_physical_tag_fixed_roles vertices h x r hx hr xr kg nonempty c code).2.2] at selected
  have masks : (some (3 * kg.length) = some n) ↔ n = 3 * kg.length := by
    simp only [Option.some.injEq]
    exact eq_comm
  simp only [masks] at selected
  exact selected.trans (fmmReturnRootGroupsIncrement kg c core n).symm

noncomputable def flatMarkedCoreReturnOriginalAllocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c)
    (code : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c)) :
    FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c) :=
  ⟨flatMarkedCoreReturnPhysicalTag vertices h x r kg c code,
    (flat_marked_core_return_physical_tag_fixed_roles vertices h x r hx hr xr kg nonempty c code).1,
    flat_marked_core_return_physical_tag_EXACT_original_populations vertices h x r hx hr xr kg nonempty c core code⟩

theorem flat_marked_core_return_original_allocation_fixed_roles {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c)
    (code : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c)) :
    (∀ v, (flatMarkedCoreReturnOriginalAllocation vertices h x r hx hr xr kg nonempty c core code).tag v = some 0 ↔ v = x) ∧
    (flatMarkedCoreReturnOriginalAllocation vertices h x r hx hr xr kg nonempty c core code).tag r = some (3 * kg.length) :=
  (flat_marked_core_return_physical_tag_fixed_roles vertices h x r hx hr xr kg nonempty c code).2

theorem flat_marked_core_return_original_allocation_injective {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c)
    (first second : FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c))
    (same : flatMarkedCoreReturnOriginalAllocation vertices h x r hx hr xr kg nonempty c core first =
      flatMarkedCoreReturnOriginalAllocation vertices h x r hx hr xr kg nonempty c core second) : first = second :=
  flat_marked_core_return_physical_tag_code_injective vertices h x r kg c first second
    (congrArg FlatMarkedRootAllocation.tag same)

abbrev FlatMarkedCoreReturnFixedAllocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (kg : List (Nat × Nat)) (c : Nat) :=
  {allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups kg c) //
    (∀ v, allocation.tag v = some 0 ↔ v = x) ∧ allocation.tag r = some (3 * kg.length)}

noncomputable def flatMarkedCoreReturnDeleteAllocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) :
    FlatMarkedPortalAllocation (subtypeListing vertices (fun v => v ≠ r))
      (⟨h, hr⟩ : {v // v ≠ r}) (⟨x, xr⟩ : {v // v ≠ r}) (flatMarkedCoreReturnLabelGroups kg c) := by
  have smaller : 1 :: flatMarkedCoreReturnLabelGroups kg c = flatMarkedRootLabelGroups kg (c - 1) := by
    cases kg with
    | nil => exact False.elim (nonempty rfl)
    | cons pair rest => rw [flat_marked_root_label_groups_first_portal, flat_marked_core_return_label_groups_exact]
  refine ⟨⟨fun v => allocation.val.tag v.val, ?_, ?_⟩, ?_⟩
  · intro v
    exact (allocation.val.entry v.val).trans ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
  · intro n
    have split := fmmReturnPointSelectionSplit vertices r (fun v => allocation.val.tag v = some n)
    rw [allocation.val.population n, allocation.property.2] at split
    have masks : (some (3 * kg.length) = some n) ↔ n = 3 * kg.length := by
      simp only [Option.some.injEq]
      exact eq_comm
    simp only [masks] at split
    rw [fmmReturnRootGroupsIncrement kg c core n] at split
    rw [smaller]
    exact Nat.add_left_cancel split.symm
  · intro v
    exact (allocation.property.1 v.val).trans ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩

noncomputable def flatMarkedCoreReturnFixedAllocationCode {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) :
    FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c) :=
  (flatMarkedCoreReturnLabelCodeFrameLabels vertices h x r hx hr xr (flatMarkedCoreReturnLabelGroups kg c)).backward
    (flatMarkedPortalAllocationToFrame (subtypeListing vertices (fun v => v ≠ r))
      (fun same => hx (congrArg Subtype.val same)) (flatMarkedCoreReturnLabelGroups kg c)
      (flatMarkedCoreReturnDeleteAllocation vertices h x r hr xr kg nonempty c core allocation))

theorem flat_marked_core_return_fixed_allocation_code_allocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c)
    (allocation : FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) :
    flatMarkedCoreReturnOriginalAllocation vertices h x r hx hr xr kg nonempty c core
      (flatMarkedCoreReturnFixedAllocationCode vertices h x r hx hr xr kg nonempty c core allocation) = allocation.val := by
  let reduced := subtypeListing vertices (fun v => v ≠ r)
  let entry : {v // v ≠ r} := ⟨h, hr⟩
  let mark : {v // v ≠ r} := ⟨x, xr⟩
  have different : mark ≠ entry := fun same => hx (congrArg Subtype.val same)
  let deleted := flatMarkedCoreReturnDeleteAllocation vertices h x r hr xr kg nonempty c core allocation
  let frame := flatMarkedPortalAllocationToFrame reduced different (flatMarkedCoreReturnLabelGroups kg c) deleted
  let labels := flatMarkedCoreReturnLabelCodeFrameLabels vertices h x r hx hr xr (flatMarkedCoreReturnLabelGroups kg c)
  apply flat_marked_root_allocation_ext
  funext v
  by_cases atReturn : v = r
  · subst v
    exact (flat_marked_core_return_physical_tag_fixed_roles vertices h x r hx hr xr kg nonempty c
      (flatMarkedCoreReturnFixedAllocationCode vertices h x r hx hr xr kg nonempty c core allocation)).2.2.trans allocation.property.2.symm
  · have tag := fmmReturnPhysicalTagReducedFrame vertices h x r hx hr xr kg c (labels.backward frame) ⟨v, atReturn⟩
    rw [labels.right_inverse] at tag
    have inverse := flat_marked_portal_allocation_frame_allocation reduced different (flatMarkedCoreReturnLabelGroups kg c) deleted
    have point := congrArg (fun a : FlatMarkedPortalAllocation reduced entry mark (flatMarkedCoreReturnLabelGroups kg c) => a.val.tag ⟨v, atReturn⟩) inverse
    exact tag.trans point

noncomputable def flatMarkedCoreReturnFixedAllocationLabels {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c) :
    LabelIso (FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedCoreReturnLabelGroups kg c))
      (FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) where
  forward code := ⟨flatMarkedCoreReturnOriginalAllocation vertices h x r hx hr xr kg nonempty c core code,
    flat_marked_core_return_original_allocation_fixed_roles vertices h x r hx hr xr kg nonempty c core code⟩
  backward := flatMarkedCoreReturnFixedAllocationCode vertices h x r hx hr xr kg nonempty c core
  left_inverse code := by
    apply flat_marked_core_return_original_allocation_injective vertices h x r hx hr xr kg nonempty c core
    exact flat_marked_core_return_fixed_allocation_code_allocation vertices h x r hx hr xr kg nonempty c core _
  right_inverse allocation := Subtype.ext
    (flat_marked_core_return_fixed_allocation_code_allocation vertices h x r hx hr xr kg nonempty c core allocation)

noncomputable def flatMarkedCoreReturnFixedAllocationListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (nonempty : kg ≠ []) (c : Nat) (core : 2 ≤ c) :
    FiniteListing (FlatMarkedCoreReturnFixedAllocation vertices h x r kg c) :=
  listingViaLabels (flatMarkedCoreReturnFixedAllocationLabels vertices h x r hx hr xr kg nonempty c core).symm
    (flatMarkedCoreReturnLabelCodeListing vertices h x r (flatMarkedCoreReturnLabelGroups kg c))

theorem flat_marked_core_return_original_fixed_allocation_native_count {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (kg : List (Nat × Nat)) (c : Nat) (core : 2 ≤ c)
    (shape : FlatMarkedLiteralShape vertices.elements.length kg c) :
    flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedCoreReturnLabelGroups kg c) =
      some (finiteCardinality ⟨flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr kg shape.1 c core⟩) := by
  let labels := flatMarkedCoreReturnFixedAllocationLabels vertices h x r hx hr xr kg shape.1 c core
  have count := cardinality_bijection
    ⟨flatMarkedCoreReturnLabelCodeListing vertices h x r (flatMarkedCoreReturnLabelGroups kg c)⟩
    ⟨flatMarkedCoreReturnFixedAllocationListing vertices h x r hx hr xr kg shape.1 c core⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (flat_marked_core_return_physical_label_code_source_count vertices h x r hx hr xr kg c core shape).trans
    (congrArg some count)

end ReducibleFlow.Formal

