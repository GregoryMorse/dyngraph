module
public import TwoProtectedMassAssembly
public import SingleProtectedAssemblyTransport

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def twoProtectedFirstBlock (selected : V → Prop) :
    SeparatedAnchorBlock (TwoMarkCoordinates V) none (some none) :=
  ⟨⟨fun v => match v with | none => True | some none => False | some (some v) => selected v,
    True.intro⟩, fun impossible => impossible⟩

def twoProtectedFirstBlockLabels (V : Type u) :
    LabelIso (SeparatedAnchorBlock (TwoMarkCoordinates V) none (some none)) (V → Prop) where
  forward block v := block.val.val (some (some v))
  backward := twoProtectedFirstBlock
  left_inverse block := by
    apply Subtype.ext
    apply Subtype.ext
    funext v
    apply propext
    cases v with
    | none => exact ⟨fun _ => block.val.property, fun _ => True.intro⟩
    | some v =>
      cases v with
      | none => exact ⟨False.elim, block.property⟩
      | some v => exact Iff.rfl
  right_inverse _ := rfl

def twoProtectedSelectedLabels (selected : V → Prop) :
    LabelIso {v : TwoMarkCoordinates V // (twoProtectedFirstBlock selected).val.val v}
      (Option {v : V // selected v}) where
  forward v := match v with
    | ⟨none, _⟩ => none
    | ⟨some none, impossible⟩ => False.elim impossible
    | ⟨some (some v), chosen⟩ => some ⟨v, chosen⟩
  backward v := match v with
    | none => ⟨none, True.intro⟩
    | some v => ⟨some (some v.val), v.property⟩
  left_inverse v := by
    rcases v with ⟨v, chosen⟩
    cases v with
    | none => rfl
    | some v =>
      cases v with
      | none => exact False.elim chosen
      | some v => rfl
  right_inverse v := by cases v <;> rfl

def twoProtectedComplementLabels (selected : V → Prop) :
    LabelIso {v : TwoMarkCoordinates V // ¬ (twoProtectedFirstBlock selected).val.val v}
      (Option {v : V // ¬ selected v}) where
  forward v := match v with
    | ⟨none, absent⟩ => False.elim (absent True.intro)
    | ⟨some none, _⟩ => none
    | ⟨some (some v), absent⟩ => some ⟨v, absent⟩
  backward v := match v with
    | none => ⟨some none, fun impossible => impossible⟩
    | some v => ⟨some (some v.val), v.property⟩
  left_inverse v := by
    rcases v with ⟨v, absent⟩
    cases v with
    | none => exact False.elim (absent True.intro)
    | some v => cases v <;> rfl
  right_inverse v := by cases v <;> rfl

theorem two_protected_selected_total (vertices : FiniteListing V) (a b : Nat) (mass : V → Nat)
    (selected : V → Prop) :
    ((subtypeListing (twoMarkVertices vertices) (twoProtectedFirstBlock selected).val.val).elements.map
      (fun v => twoMarkMass a b mass v.val)).sum =
      a + (sortedMassList ((subtypeListing vertices selected).elements.map (fun v => mass v.val))).sum := by
  have transported := weighted_sum_relabel
    (subtypeListing (twoMarkVertices vertices) (twoProtectedFirstBlock selected).val.val)
    (protectedBlockVertices (subtypeListing vertices selected)) (twoProtectedSelectedLabels selected)
    (fun v => twoMarkMass a b mass v.val) (protectedMass a (fun v => mass v.val)) (by
      intro v
      rcases v with ⟨v, chosen⟩
      cases v with
      | none => rfl
      | some v =>
        cases v with
        | none => exact False.elim chosen
        | some v => rfl)
  rw [sorted_mass_list_total]
  exact transported.trans (by simp only [protectedBlockVertices, List.map_cons,
    List.map_map, List.sum_cons, Function.comp_def, protectedMass])

theorem two_protected_selected_kernel (vertices : FiniteListing V) (a b : Nat)
    (mass : V → Nat) (selected : V → Prop) (t : Nat) :
    fixedRootMassKernel
      (subtypeListing (twoMarkVertices vertices) (twoProtectedFirstBlock selected).val.val)
      (fun v => twoMarkMass a b mass v.val) ⟨none, True.intro⟩ t =
      listProtectedBlockMassKernel a
        (sortedMassList ((subtypeListing vertices selected).elements.map (fun v => mass v.val))) t := by
  have transported := fixed_root_mass_kernel_relabel
    (subtypeListing (twoMarkVertices vertices) (twoProtectedFirstBlock selected).val.val)
    (protectedBlockVertices (subtypeListing vertices selected)) (twoProtectedSelectedLabels selected)
    (fun v => twoMarkMass a b mass v.val) (protectedMass a (fun v => mass v.val)) (by
      intro v
      rcases v with ⟨v, chosen⟩
      cases v with
      | none => rfl
      | some v =>
        cases v with
        | none => exact False.elim chosen
        | some v => rfl) ⟨none, True.intro⟩ t
  change _ = fixedRootMassKernel (protectedBlockVertices (subtypeListing vertices selected))
    (protectedMass a (fun v => mass v.val)) none t at transported
  rw [fixed_root_option_kernel] at transported
  exact transported.trans (protected_block_mass_sorted_state _ _ a t)

theorem two_protected_complement_assembly (vertices : FiniteListing V) (a b : Nat) (mass : V → Nat)
    (selected : V → Prop) (value : Nat → List Nat → Int) :
    singleProtectedMassAssemblySum
      (subtypeListing (twoMarkVertices vertices) (fun v => ¬ (twoProtectedFirstBlock selected).val.val v))
      (fun v => twoMarkMass a b mass v.val) (separatedComplementMark (twoProtectedFirstBlock selected)) value =
      listSingleProtectedMassAssemblySum b
        (sortedMassList ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun v => mass v.val))) value := by
  have transported := single_protected_mass_assembly_relabel
    (subtypeListing (twoMarkVertices vertices) (fun v => ¬ (twoProtectedFirstBlock selected).val.val v))
    (protectedBlockVertices (subtypeListing vertices (fun v => ¬ selected v))) (twoProtectedComplementLabels selected)
    (fun v => twoMarkMass a b mass v.val) (protectedMass b (fun v => mass v.val)) (by
      intro v
      rcases v with ⟨v, absent⟩
      cases v with
      | none => exact False.elim (absent True.intro)
      | some v => cases v <;> rfl) (separatedComplementMark (twoProtectedFirstBlock selected)) value
  exact transported.trans (single_protected_mass_assembly_sorted_state _ _ b value)

noncomputable def listTwoProtectedMassAssemblySum (a b : Nat) (weights : List Nat)
    (value : Nat → Nat → List Nat → Int) : Int :=
  twoProtectedMassAssemblySum (twoMarkVertices (finListing weights.length))
    (twoMarkMass a b (fun i => weights[i.val]'i.isLt)) none (some none) value

theorem list_two_protected_mass_assembly_subset_recurrence (a b : Nat) (weights : List Nat)
    (value : Nat → Nat → List Nat → Int) :
    listTwoProtectedMassAssemblySum a b weights value =
      ((predicateListing (finListing weights.length).elements (finListing weights.length).complete).elements.map
        (fun selected =>
          let retained := sortedMassList ((subtypeListing (finListing weights.length) selected).elements.map
            (fun i => weights[i.val.val]'i.val.isLt))
          let remainder := sortedMassList ((subtypeListing (finListing weights.length) (fun i => ¬ selected i)).elements.map
            (fun i => weights[i.val.val]'i.val.isLt))
          ((finListing (a + retained.sum + 1)).elements.map (fun t =>
            listProtectedBlockMassKernel a retained t.val *
              listSingleProtectedMassAssemblySum b remainder (value t.val))).sum)).sum := by
  let vertices := finListing weights.length
  let mass : Fin weights.length → Nat := fun i => weights[i.val]'i.isLt
  unfold listTwoProtectedMassAssemblySum
  rw [two_protected_mass_assembly_anchor_recurrence]
  refine (weighted_sum_relabel_integer
    (predicateListing vertices.elements vertices.complete)
    (separatedAnchorBlockListing (twoMarkVertices vertices) none (some none))
    (twoProtectedFirstBlockLabels (Fin weights.length)).symm _ _ ?_).symm
  intro selected
  change _ =
    ((finListing (((subtypeListing (twoMarkVertices vertices) (twoProtectedFirstBlock selected).val.val).elements.map
      (fun v => twoMarkMass a b mass v.val)).sum + 1)).elements.map (fun t =>
      fixedRootMassKernel (subtypeListing (twoMarkVertices vertices) (twoProtectedFirstBlock selected).val.val)
        (fun v => twoMarkMass a b mass v.val) ⟨none, True.intro⟩ t.val *
        singleProtectedMassAssemblySum
          (subtypeListing (twoMarkVertices vertices) (fun v => ¬ (twoProtectedFirstBlock selected).val.val v))
          (fun v => twoMarkMass a b mass v.val) (separatedComplementMark (twoProtectedFirstBlock selected))
          (value t.val))).sum
  rw [two_protected_selected_total]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  rw [two_protected_selected_kernel, two_protected_complement_assembly]

end ReducibleFlow.Formal

