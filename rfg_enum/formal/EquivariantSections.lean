module
public import InvariantSubsetPermutations
public import FinitePiBoundary

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {I : Type u}

abbrev EquivariantSection (permutation : LabelIso I I) (fiber : I → Type w)
    (step : ∀ i, fiber i → fiber (permutation.forward i)) :=
  {data : ∀ i, fiber i // ∀ i, step i (data i) = data (permutation.forward i)}

def restrictedSectionStep (permutation : LabelIso I I) (selected : InvariantPredicate permutation)
    (fiber : I → Type w) (step : ∀ i, fiber i → fiber (permutation.forward i))
    (i : {i // selected.val i}) :
    fiber i.val → fiber ((invariantSubsetPermutation permutation selected).forward i).val := step i.val

def restrictEquivariantSection (permutation : LabelIso I I) (selected : InvariantPredicate permutation)
    (fiber : I → Type w) (step : ∀ i, fiber i → fiber (permutation.forward i))
    (data : EquivariantSection permutation fiber step) :
    EquivariantSection (invariantSubsetPermutation permutation selected) (fun i => fiber i.val)
      (restrictedSectionStep permutation selected fiber step) :=
  ⟨fun i => data.val i.val, fun i => data.property i.val⟩

noncomputable def joinEquivariantSections (permutation : LabelIso I I)
    (selected : InvariantPredicate permutation) (fiber : I → Type w)
    (step : ∀ i, fiber i → fiber (permutation.forward i))
    (left : EquivariantSection (invariantSubsetPermutation permutation selected) (fun i => fiber i.val)
      (restrictedSectionStep permutation selected fiber step))
    (right : EquivariantSection
      (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
      (fun i => fiber i.val)
      (restrictedSectionStep permutation (complementInvariantPredicate permutation selected) fiber step)) :
    EquivariantSection permutation fiber step := by
  classical
  refine ⟨fun i => if member : selected.val i then left.val ⟨i, member⟩ else right.val ⟨i, member⟩, ?_⟩
  intro i
  by_cases member : selected.val i
  · have next := (selected.property i).mp member
    simp only [dif_pos member, dif_pos next]
    exact left.property ⟨i, member⟩
  · have next : ¬ selected.val (permutation.forward i) :=
      fun yes => member ((selected.property i).mpr yes)
    simp only [dif_neg member, dif_neg next]
    exact right.property ⟨i, member⟩

theorem restrict_join_equivariant_sections_left (permutation : LabelIso I I)
    (selected : InvariantPredicate permutation) (fiber : I → Type w)
    (step : ∀ i, fiber i → fiber (permutation.forward i)) (left right) :
    restrictEquivariantSection permutation selected fiber step
      (joinEquivariantSections permutation selected fiber step left right) = left := by
  classical
  apply Subtype.ext
  funext i
  exact dif_pos i.property

theorem restrict_join_equivariant_sections_right (permutation : LabelIso I I)
    (selected : InvariantPredicate permutation) (fiber : I → Type w)
    (step : ∀ i, fiber i → fiber (permutation.forward i)) (left right) :
    restrictEquivariantSection permutation (complementInvariantPredicate permutation selected) fiber step
      (joinEquivariantSections permutation selected fiber step left right) = right := by
  classical
  apply Subtype.ext
  funext i
  exact dif_neg i.property

theorem join_restrict_equivariant_sections (permutation : LabelIso I I)
    (selected : InvariantPredicate permutation) (fiber : I → Type w)
    (step : ∀ i, fiber i → fiber (permutation.forward i))
    (data : EquivariantSection permutation fiber step) :
    joinEquivariantSections permutation selected fiber step
      (restrictEquivariantSection permutation selected fiber step data)
      (restrictEquivariantSection permutation (complementInvariantPredicate permutation selected) fiber step data) =
        data := by
  classical
  apply Subtype.ext
  funext i
  change (if member : selected.val i then data.val i else data.val i) = data.val i
  split <;> rfl

noncomputable def equivariantSectionSplitLabels (permutation : LabelIso I I)
    (selected : InvariantPredicate permutation) (fiber : I → Type w)
    (step : ∀ i, fiber i → fiber (permutation.forward i)) :
    LabelIso (EquivariantSection permutation fiber step)
      (EquivariantSection (invariantSubsetPermutation permutation selected) (fun i => fiber i.val)
        (restrictedSectionStep permutation selected fiber step) ×
      EquivariantSection (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (fun i => fiber i.val)
        (restrictedSectionStep permutation (complementInvariantPredicate permutation selected) fiber step)) where
  forward data := ⟨restrictEquivariantSection permutation selected fiber step data,
    restrictEquivariantSection permutation (complementInvariantPredicate permutation selected) fiber step data⟩
  backward pair := joinEquivariantSections permutation selected fiber step pair.fst pair.snd
  left_inverse := join_restrict_equivariant_sections permutation selected fiber step
  right_inverse pair := Prod.ext
    (restrict_join_equivariant_sections_left permutation selected fiber step pair.fst pair.snd)
    (restrict_join_equivariant_sections_right permutation selected fiber step pair.fst pair.snd)

noncomputable def equivariantSectionListing (indices : FiniteListing I) (permutation : LabelIso I I)
    (fiber : I → Type w) (listings : ∀ i, FiniteListing (fiber i))
    (step : ∀ i, fiber i → fiber (permutation.forward i)) :
    FiniteListing (EquivariantSection permutation fiber step) :=
  subtypeListing (generalPiListing indices listings) _

theorem equivariant_section_split_count (indices : FiniteListing I) (permutation : LabelIso I I)
    (selected : InvariantPredicate permutation) (fiber : I → Type w)
    (listings : ∀ i, FiniteListing (fiber i)) (step : ∀ i, fiber i → fiber (permutation.forward i)) :
    finiteCardinality ⟨equivariantSectionListing indices permutation fiber listings step⟩ =
      finiteCardinality ⟨equivariantSectionListing (subtypeListing indices selected.val)
        (invariantSubsetPermutation permutation selected) (fun i => fiber i.val) (fun i => listings i.val)
        (restrictedSectionStep permutation selected fiber step)⟩ *
      finiteCardinality ⟨equivariantSectionListing (subtypeListing indices (fun i => ¬ selected.val i))
        (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
        (fun i => fiber i.val) (fun i => listings i.val)
        (restrictedSectionStep permutation (complementInvariantPredicate permutation selected) fiber step)⟩ := by
  let left := equivariantSectionListing (subtypeListing indices selected.val)
    (invariantSubsetPermutation permutation selected) (fun i => fiber i.val) (fun i => listings i.val)
    (restrictedSectionStep permutation selected fiber step)
  let right := equivariantSectionListing (subtypeListing indices (fun i => ¬ selected.val i))
    (invariantSubsetPermutation permutation (complementInvariantPredicate permutation selected))
    (fun i => fiber i.val) (fun i => listings i.val)
    (restrictedSectionStep permutation (complementInvariantPredicate permutation selected) fiber step)
  let labels := equivariantSectionSplitLabels permutation selected fiber step
  exact (cardinality_bijection ⟨equivariantSectionListing indices permutation fiber listings step⟩
    ⟨productListing left right⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse).trans
      (cardinality_product ⟨left⟩ ⟨right⟩ ⟨productListing left right⟩)

end ReducibleFlow.Formal

