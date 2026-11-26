module
public import FlatMarkedLastConeLabelFactor
public import FlatMarkedAllocationFrameCounting
public import TerminalRelabeling

@[expose] public section

/-! Original last-cone allocations and reduced physical labels, in both directions. -/
namespace ReducibleFlow.Formal
universe u
open Classical

public theorem lastConeRootGroups (front : List (Nat × Nat)) (k g c : Nat) :
    flatMarkedRootLabelGroups (front ++ [(k - 1,g)]) c = 1 :: flatMarkedLastConeLabelGroups front k g c := by
  cases front with
  | nil => rfl
  | cons first rest => exact flat_marked_root_label_groups_first_portal _ _ _ _

public theorem lastConeIncrement (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k) (n : Nat) :
    (flatMarkedRootLabelGroups (front ++ [(k,g)]) c)[n]?.getD 0 =
      (if n = 3 * front.length + 1 then 1 else 0) +
        (flatMarkedRootLabelGroups (front ++ [(k - 1,g)]) c)[n]?.getD 0 := by
  induction front generalizing n with
  | nil =>
    cases n with
    | zero => simp [flatMarkedRootLabelGroups]
    | succ n =>
      cases n with
      | zero => simp only [flatMarkedRootLabelGroups, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, List.length_nil, Nat.mul_zero, Nat.zero_add, ite_true]; omega
      | succ n =>
        simp [flatMarkedRootLabelGroups]
  | cons first rest ih =>
    cases n with
    | zero => simp [flatMarkedRootLabelGroups]
    | succ n =>
      cases n with
      | zero => simp [flatMarkedRootLabelGroups]
      | succ n =>
        cases n with
        | zero => simp [flatMarkedRootLabelGroups]; omega
        | succ n =>
          have shifted : (n + 1 + 1 + 1 = 3 * (rest.length + 1) + 1) ↔ n = 3 * rest.length + 1 := by omega
          simpa only [List.cons_append, flatMarkedRootLabelGroups, List.flatMap_cons, List.cons_append,
            List.getElem?_cons_succ, List.length_cons, List.nil_append, shifted] using ih n

public theorem lastConeSelectionSplit {V : Type u} (vertices : FiniteListing V) (r : V) (test : V → Prop) :
    selectionSize vertices.elements test = (if test r then 1 else 0) +
      selectionSize (subtypeListing vertices (fun v => v ≠ r)).elements (fun v => test v.val) := by
  let others := subtypeListing vertices (fun v => v ≠ r)
  let labels := splitRootLabels r
  have same := selection_size_marked_relabel vertices (optionListing others) labels test
    (fun v => test (labels.backward v)) (fun v => by rw [labels.left_inverse])
  exact same.trans (selection_size_option_split others (fun v => test (labels.backward v)))

abbrev FlatMarkedLastConeFixedAllocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (front : List (Nat × Nat)) (k g c : Nat) :=
  {allocation : FlatMarkedRootAllocation vertices h (flatMarkedRootLabelGroups (front ++ [(k,g)]) c) //
    (∀ v, allocation.tag v = some 0 ↔ v = x) ∧ allocation.tag r = some (3 * front.length + 1)}

noncomputable def flatMarkedLastConeDeleteAllocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c) :
    FlatMarkedPortalAllocation (subtypeListing vertices (fun v => v ≠ r))
      (⟨h, hr⟩ : {v // v ≠ r}) (⟨x, xr⟩ : {v // v ≠ r}) (flatMarkedLastConeLabelGroups front k g c) := by
  refine ⟨⟨fun v => allocation.val.tag v.val, ?_, ?_⟩, ?_⟩
  · intro v
    exact (allocation.val.entry v.val).trans ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩
  · intro n
    have split := lastConeSelectionSplit vertices r (fun v => allocation.val.tag v = some n)
    rw [allocation.val.population n,allocation.property.2] at split
    have mask : (some (3 * front.length + 1) = some n) ↔ n = 3 * front.length + 1 := by
      simp only [Option.some.injEq]; exact eq_comm
    simp only [mask] at split
    rw [lastConeIncrement front k g c positive n,lastConeRootGroups] at split
    exact Nat.add_left_cancel split.symm
  · intro v
    exact (allocation.property.1 v.val).trans ⟨fun same => Subtype.ext same, fun same => congrArg Subtype.val same⟩

noncomputable def flatMarkedLastConeRestoreAllocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k)
    (allocation : FlatMarkedPortalAllocation (subtypeListing vertices (fun v => v ≠ r))
      (⟨h, hr⟩ : {v // v ≠ r}) (⟨x, xr⟩ : {v // v ≠ r}) (flatMarkedLastConeLabelGroups front k g c)) :
    FlatMarkedLastConeFixedAllocation vertices h x r front k g c := by
  let tag := fun v => if atReturn : v = r then some (3 * front.length + 1)
    else allocation.val.tag ⟨v,atReturn⟩
  refine ⟨⟨tag, ?_, ?_⟩, ?_, ?_⟩
  · intro v
    by_cases same : v = r
    · simp [tag,same,Ne.symm hr]
    · simp only [tag,dite_eq_right same,allocation.val.entry,Subtype.mk.injEq]
  · intro n
    have split := lastConeSelectionSplit vertices r (fun v => tag v = some n)
    have pointwise : (fun v : {v // v ≠ r} => tag v.val = some n) = (fun v => allocation.val.tag v = some n) := by
      funext v; simp only [tag,dite_eq_right v.property]
    rw [pointwise,allocation.val.population n] at split
    have mask : (some (3 * front.length + 1) = some n) ↔ n = 3 * front.length + 1 := by
      simp only [Option.some.injEq]; exact eq_comm
    simp only [tag,dite_eq_left rfl,mask] at split
    rw [lastConeIncrement front k g c positive n,lastConeRootGroups]
    exact split
  · intro v
    by_cases same : v = r
    · simp [tag,same,Ne.symm xr]
    · simp only [tag,dite_eq_right same,allocation.property,Subtype.mk.injEq]
  · simp only [tag,dite_eq_left rfl]

theorem flat_marked_last_cone_restore_delete_allocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k)
    (allocation : FlatMarkedLastConeFixedAllocation vertices h x r front k g c) :
    flatMarkedLastConeRestoreAllocation vertices h x r hr xr front k g c positive
      (flatMarkedLastConeDeleteAllocation vertices h x r hr xr front k g c positive allocation) = allocation := by
  apply Subtype.ext
  apply flat_marked_root_allocation_ext
  funext v
  by_cases same : v = r
  · subst v
    simp only [flatMarkedLastConeRestoreAllocation]
    exact allocation.property.2.symm
  · simp only [flatMarkedLastConeRestoreAllocation,flatMarkedLastConeDeleteAllocation,dite_eq_right same]

theorem flat_marked_last_cone_delete_restore_allocation {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k)
    (allocation : FlatMarkedPortalAllocation (subtypeListing vertices (fun v => v ≠ r))
      (⟨h,hr⟩ : {v // v ≠ r}) (⟨x,xr⟩ : {v // v ≠ r}) (flatMarkedLastConeLabelGroups front k g c)) :
    flatMarkedLastConeDeleteAllocation vertices h x r hr xr front k g c positive
      (flatMarkedLastConeRestoreAllocation vertices h x r hr xr front k g c positive allocation) = allocation := by
  apply Subtype.ext
  apply flat_marked_root_allocation_ext
  funext v
  simp only [flatMarkedLastConeRestoreAllocation,flatMarkedLastConeDeleteAllocation,dite_eq_right v.property]

noncomputable def flatMarkedLastConeFixedAllocationLabels {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k) :
    LabelIso (FlatMarkedCoreReturnLabelCode vertices h x r (flatMarkedLastConeLabelGroups front k g c))
      (FlatMarkedLastConeFixedAllocation vertices h x r front k g c) := by
  let reduced := subtypeListing vertices (fun v => v ≠ r)
  let entry : {v // v ≠ r} := ⟨h,hr⟩
  let mark : {v // v ≠ r} := ⟨x,xr⟩
  have different : mark ≠ entry := fun same => hx (congrArg Subtype.val same)
  let codes := flatMarkedCoreReturnLabelCodeFrameLabels vertices h x r hx hr xr
    (flatMarkedLastConeLabelGroups front k g c)
  let frames := flatMarkedPortalAllocationFrameLabels reduced different (flatMarkedLastConeLabelGroups front k g c)
  let restored : LabelIso (FlatMarkedPortalAllocation reduced entry mark (flatMarkedLastConeLabelGroups front k g c))
      (FlatMarkedLastConeFixedAllocation vertices h x r front k g c) :=
    ⟨flatMarkedLastConeRestoreAllocation vertices h x r hr xr front k g c positive,
      flatMarkedLastConeDeleteAllocation vertices h x r hr xr front k g c positive,
      flat_marked_last_cone_delete_restore_allocation vertices h x r hr xr front k g c positive,
      flat_marked_last_cone_restore_delete_allocation vertices h x r hr xr front k g c positive⟩
  exact (codes.trans frames.symm).trans restored

noncomputable def flatMarkedLastConeFixedAllocationListing {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k) :
    FiniteListing (FlatMarkedLastConeFixedAllocation vertices h x r front k g c) :=
  listingViaLabels (flatMarkedLastConeFixedAllocationLabels vertices h x r hx hr xr front k g c positive).symm
    (flatMarkedCoreReturnLabelCodeListing vertices h x r (flatMarkedLastConeLabelGroups front k g c))

theorem flat_marked_last_cone_original_fixed_allocation_native_count {V : Type u}
    (vertices : FiniteListing V) (h x r : V) (hx : x ≠ h) (hr : h ≠ r) (xr : x ≠ r)
    (front : List (Nat × Nat)) (k g c : Nat) (positive : 1 ≤ k)
    (shape : FlatMarkedLiteralShape vertices.elements.length (front ++ [(k,g)]) c) :
    flatMarkedLabelsNative (vertices.elements.length - 3) (flatMarkedLastConeLabelGroups front k g c) =
      some (finiteCardinality ⟨flatMarkedLastConeFixedAllocationListing vertices h x r hx hr xr front k g c positive⟩) := by
  let labels := flatMarkedLastConeFixedAllocationLabels vertices h x r hx hr xr front k g c positive
  have count := cardinality_bijection
    ⟨flatMarkedCoreReturnLabelCodeListing vertices h x r (flatMarkedLastConeLabelGroups front k g c)⟩
    ⟨flatMarkedLastConeFixedAllocationListing vertices h x r hx hr xr front k g c positive⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (flat_marked_last_cone_physical_label_code_source_count vertices h x r hx hr xr front k g c positive shape).trans
    (congrArg some count)

end ReducibleFlow.Formal

