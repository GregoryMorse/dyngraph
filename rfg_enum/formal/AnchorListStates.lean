module
public import MassAssemblyTransport

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

def sumAnchorBlock (selected : V → Prop) : UnrootedAnchorBlock (Sum Unit V) (Sum.inl ()) :=
  ⟨fun v => match v with | .inl _ => True | .inr v => selected v, trivial⟩

def sumAnchorBlockLabels (V : Type u) :
    LabelIso (UnrootedAnchorBlock (Sum Unit V) (Sum.inl ())) (V → Prop) where
  forward block := fun v => block.val (Sum.inr v)
  backward := sumAnchorBlock
  left_inverse block := by
    apply Subtype.ext
    funext v
    apply propext
    cases v with
    | inl unit => cases unit; exact ⟨fun _ => block.property, fun _ => trivial⟩
    | inr v => exact Iff.rfl
  right_inverse selected := rfl

def sumAnchorSelectedLabels (selected : V → Prop) :
    LabelIso {v : Sum Unit V // (sumAnchorBlock selected).val v}
      (Sum Unit {v : V // selected v}) where
  forward v := match v with
    | ⟨.inl unit, _⟩ => .inl unit
    | ⟨.inr v, member⟩ => .inr ⟨v, member⟩
  backward v := match v with
    | .inl unit => ⟨.inl unit, trivial⟩
    | .inr v => ⟨.inr v.val, v.property⟩
  left_inverse v := by rcases v with ⟨v, member⟩; cases v <;> rfl
  right_inverse v := by cases v <;> rfl

def sumAnchorComplementLabels (selected : V → Prop) :
    LabelIso {v : Sum Unit V // ¬ (sumAnchorBlock selected).val v} {v : V // ¬ selected v} where
  forward v := match v with
    | ⟨.inl _, absent⟩ => False.elim (absent trivial)
    | ⟨.inr v, absent⟩ => ⟨v, absent⟩
  backward v := ⟨.inr v.val, v.property⟩
  left_inverse v := by
    rcases v with ⟨v, absent⟩
    cases v with
    | inl unit => exact False.elim (absent trivial)
    | inr v => rfl
  right_inverse v := rfl

def sumAnchorMass (head : Nat) (mass : V → Nat) : Sum Unit V → Nat
  | .inl _ => head
  | .inr v => mass v

theorem sum_anchor_mass_list (vertices : FiniteListing V) (head : Nat) (mass : V → Nat) :
    (sumListing unitListing vertices).elements.map (sumAnchorMass head mass) =
      head :: vertices.elements.map mass := by
  simp only [sumListing, unitListing, List.map_append, List.map_map, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append]
  rfl

theorem sum_anchor_selected_masses (vertices : FiniteListing V) (head : Nat) (mass : V → Nat)
    (selected : V → Prop) :
    sortedMassList ((subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val).elements.map
        (fun v => sumAnchorMass head mass v.val)) =
      sortedMassList (head :: sortedMassList ((subtypeListing vertices selected).elements.map (fun v => mass v.val))) := by
  let source := subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val
  let target := sumListing unitListing (subtypeListing vertices selected)
  let labels := sumAnchorSelectedLabels selected
  have perm := (label_iso_listing_permutation source target labels).map
    (sumAnchorMass head (fun v : {v : V // selected v} => mass v.val))
  rw [List.map_map, sum_anchor_mass_list] at perm
  have same : source.elements.map ((sumAnchorMass head (fun v : {v : V // selected v} => mass v.val)) ∘ labels.forward) =
      source.elements.map (fun v => sumAnchorMass head mass v.val) := by
    apply List.map_congr_left
    intro v _
    rcases v with ⟨v, member⟩
    cases v <;> rfl
  rw [same] at perm
  exact (sorted_mass_permutation_equal perm).trans (sorted_mass_cons_sorted head _).symm

theorem sum_anchor_selected_total (vertices : FiniteListing V) (head : Nat) (mass : V → Nat)
    (selected : V → Prop) :
    ((subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val).elements.map
        (fun v => sumAnchorMass head mass v.val)).sum =
      head + (sortedMassList ((subtypeListing vertices selected).elements.map (fun v => mass v.val))).sum := by
  have totals := congrArg List.sum (sum_anchor_selected_masses vertices head mass selected)
  rw [sorted_mass_list_total, sorted_mass_list_total, List.sum_cons] at totals
  exact totals

theorem sum_anchor_selected_kernel (vertices : FiniteListing V) (head : Nat) (mass : V → Nat)
    (selected : V → Prop) (t : Nat) :
    blockMassKernel (subtypeListing (sumListing unitListing vertices) (sumAnchorBlock selected).val)
        (fun v => sumAnchorMass head mass v.val) t =
      listBlockMassKernel (sortedMassList
        (head :: sortedMassList ((subtypeListing vertices selected).elements.map (fun v => mass v.val)))) t :=
  (block_mass_sorted_state _ _ t).trans (congrArg (fun state => listBlockMassKernel state t)
    (sum_anchor_selected_masses vertices head mass selected))

theorem sum_anchor_complement_assembly (vertices : FiniteListing V) (head : Nat) (mass : V → Nat)
    (selected : V → Prop) (value : List Nat → Int) :
    massAssemblySum (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumAnchorBlock selected).val v))
        (fun v => sumAnchorMass head mass v.val) value =
      listMassAssemblySum (sortedMassList
        ((subtypeListing vertices (fun v => ¬ selected v)).elements.map (fun v => mass v.val))) value := by
  have transported := mass_assembly_relabel
    (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumAnchorBlock selected).val v))
    (subtypeListing vertices (fun v => ¬ selected v)) (sumAnchorComplementLabels selected)
    (fun v => sumAnchorMass head mass v.val) (fun v => mass v.val) (by
      intro v
      rcases v with ⟨v, absent⟩
      cases v with
      | inl unit => exact False.elim (absent trivial)
      | inr v => rfl) value
  exact transported.trans (mass_assembly_sorted_state _ _ value)

end ReducibleFlow.Formal

