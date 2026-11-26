module
public import SingleProtectedMassAssembly
public import MassAssemblyTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def optionAnchorBlock (selected : V → Prop) : UnrootedAnchorBlock (Option V) none :=
  ⟨protectedRetained selected, True.intro⟩

def optionAnchorComplementLabels (selected : V → Prop) :
    LabelIso {v : Option V // ¬ protectedRetained selected v} {v : V // ¬ selected v} where
  forward v := match v with
    | ⟨none, absent⟩ => False.elim (absent True.intro)
    | ⟨some v, absent⟩ => ⟨v, absent⟩
  backward v := ⟨some v.val, v.property⟩
  left_inverse v := by
    rcases v with ⟨v, absent⟩
    cases v with
    | none => exact False.elim (absent True.intro)
    | some v => rfl
  right_inverse v := rfl

theorem option_anchor_selected_total (vertices : FiniteListing V) (h : Nat) (mass : V → Nat)
    (selected : V → Prop) :
    ((subtypeListing (protectedBlockVertices vertices) (optionAnchorBlock selected).val).elements.map
      (fun v => protectedMass h mass v.val)).sum =
      h + (sortedMassList ((subtypeListing vertices selected).elements.map (fun v => mass v.val))).sum := by
  rw [sorted_mass_list_total]
  exact protected_retained_weight_sum vertices selected h mass

theorem option_anchor_selected_fixed_root_kernel (vertices : FiniteListing V) (h : Nat)
    (mass : V → Nat) (selected : V → Prop) (t : Nat) :
    fixedRootMassKernel
      (subtypeListing (protectedBlockVertices vertices) (optionAnchorBlock selected).val)
      (fun v => protectedMass h mass v.val) ⟨none, True.intro⟩ t =
      listProtectedBlockMassKernel h
        (sortedMassList ((subtypeListing vertices selected).elements.map (fun v => mass v.val))) t := by
  have transported := fixed_root_mass_kernel_relabel
    (subtypeListing (protectedBlockVertices vertices) (optionAnchorBlock selected).val)
    (protectedBlockVertices (subtypeListing vertices selected)) (protectedRetainedLabels selected)
    (fun v => protectedMass h mass v.val) (protectedMass h (fun v => mass v.val)) (by
      intro v
      rcases v with ⟨v, chosen⟩
      cases v <;> rfl) ⟨none, True.intro⟩ t
  change _ = fixedRootMassKernel (protectedBlockVertices (subtypeListing vertices selected))
    (protectedMass h (fun v => mass v.val)) none t at transported
  rw [fixed_root_option_kernel] at transported
  exact transported.trans (protected_block_mass_sorted_state _ _ h t)

theorem option_anchor_complement_assembly (vertices : FiniteListing V) (h : Nat) (mass : V → Nat)
    (selected : V → Prop) (value : List Nat → Int) :
    massAssemblySum
      (subtypeListing (protectedBlockVertices vertices) (fun v => ¬ (optionAnchorBlock selected).val v))
      (fun v => protectedMass h mass v.val) value =
      listMassAssemblySum
        (sortedMassList ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun v => mass v.val))) value := by
  have transported := mass_assembly_relabel
    (subtypeListing (protectedBlockVertices vertices) (fun v => ¬ (optionAnchorBlock selected).val v))
    (subtypeListing vertices (fun v => ¬ selected v)) (optionAnchorComplementLabels selected)
    (fun v => protectedMass h mass v.val) (fun v => mass v.val) (by
      intro v
      rcases v with ⟨v, absent⟩
      cases v with
      | none => exact False.elim (absent True.intro)
      | some v => rfl) value
  exact transported.trans (mass_assembly_sorted_state _ _ value)

noncomputable def listSingleProtectedMassAssemblySum (h : Nat) (weights : List Nat)
    (value : Nat → List Nat → Int) : Int :=
  singleProtectedMassAssemblySum (protectedBlockVertices (finListing weights.length))
    (protectedMass h (fun i => weights[i.val]'i.isLt)) none value

theorem list_single_protected_mass_assembly_subset_recurrence (h : Nat) (weights : List Nat)
    (value : Nat → List Nat → Int) :
    listSingleProtectedMassAssemblySum h weights value =
      ((predicateListing (finListing weights.length).elements (finListing weights.length).complete).elements.map
        (fun selected =>
          let retained := sortedMassList ((subtypeListing (finListing weights.length) selected).elements.map
            (fun i => weights[i.val.val]'i.val.isLt))
          let remainder := sortedMassList ((subtypeListing (finListing weights.length) (fun i => ¬ selected i)).elements.map
            (fun i => weights[i.val.val]'i.val.isLt))
          ((finListing (h + retained.sum + 1)).elements.map (fun t =>
            listProtectedBlockMassKernel h retained t.val *
              listMassAssemblySum remainder (value t.val))).sum)).sum := by
  let vertices := finListing weights.length
  let mass : Fin weights.length → Nat := fun i => weights[i.val]'i.isLt
  unfold listSingleProtectedMassAssemblySum
  rw [single_protected_mass_assembly_anchor_recurrence]
  refine (weighted_sum_relabel_integer
    (predicateListing vertices.elements vertices.complete)
    (unrootedAnchorBlockListing (protectedBlockVertices vertices) none)
    (rootRetainedOptionPredicateLabels (Fin weights.length)).symm _ _ ?_).symm
  intro selected
  change _ =
    ((finListing (((subtypeListing (protectedBlockVertices vertices) (optionAnchorBlock selected).val).elements.map
      (fun v => protectedMass h mass v.val)).sum + 1)).elements.map (fun t =>
      fixedRootMassKernel (subtypeListing (protectedBlockVertices vertices) (optionAnchorBlock selected).val)
        (fun v => protectedMass h mass v.val) ⟨none, True.intro⟩ t.val *
        massAssemblySum
          (subtypeListing (protectedBlockVertices vertices) (fun v => ¬ (optionAnchorBlock selected).val v))
          (fun v => protectedMass h mass v.val) (value t.val))).sum
  rw [option_anchor_selected_total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [option_anchor_selected_fixed_root_kernel, option_anchor_complement_assembly]

end ReducibleFlow.Formal

