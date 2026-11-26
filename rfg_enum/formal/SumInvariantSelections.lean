module
public import NumericAnchoredBlockTransition
public import EquivariantMarkedBlockOrbitSigns

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def sumLeftInvariantMark (first : LabelIso V V) (second : LabelIso W W) :
    InvariantPredicate (first.sum second) :=
  ⟨Sum.elim (fun _ => True) (fun _ => False), by intro vertex; cases vertex <;> exact Iff.rfl⟩

def sumInvariantSelectionLabels (first : LabelIso V V) (second : LabelIso W W) :
    LabelIso (InvariantPredicate (first.sum second)) (InvariantPredicate first × InvariantPredicate second) where
  forward selected :=
    (⟨fun vertex => selected.val (.inl vertex), fun vertex => selected.property (.inl vertex)⟩,
      ⟨fun vertex => selected.val (.inr vertex), fun vertex => selected.property (.inr vertex)⟩)
  backward selected := markedOrbitSumPredicate first second selected.fst selected.snd
  left_inverse selected := by
    apply Subtype.ext
    funext vertex
    cases vertex <;> rfl
  right_inverse selected := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)

theorem sum_invariant_selection_integer_sum (leftVertices : FiniteListing V) (rightVertices : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (weight : InvariantPredicate (first.sum second) → Int) :
    ((invariantPredicateListing (sumListing leftVertices rightVertices) (first.sum second)).elements.map weight).sum =
      ((invariantPredicateListing leftVertices first).elements.map (fun left =>
        ((invariantPredicateListing rightVertices second).elements.map (fun right =>
          weight (markedOrbitSumPredicate first second left right))).sum)).sum := by
  let labels := sumInvariantSelectionLabels first second
  let target := productListing (invariantPredicateListing leftVertices first) (invariantPredicateListing rightVertices second)
  have transported := weighted_sum_relabel_integer
    (invariantPredicateListing (sumListing leftVertices rightVertices) (first.sum second)) target labels weight
    (fun selected => weight (labels.backward selected))
    (fun selected => congrArg weight (labels.left_inverse selected).symm)
  exact transported.trans (weighted_product_sum_integer
    (invariantPredicateListing leftVertices first) (invariantPredicateListing rightVertices second)
    (fun selected => weight (labels.backward selected)))

def sumInvariantSelectedLeftLabels (first : LabelIso V V) (second : LabelIso W W)
    (left : InvariantPredicate first) (right : InvariantPredicate second) :
    LabelIso
      {vertex : {vertex : Sum V W // (markedOrbitSumPredicate first second left right).val vertex} //
        (sumLeftInvariantMark first second).val vertex.val}
      {vertex : V // left.val vertex} where
  forward value := match value with
    | ⟨⟨.inl vertex, chosen⟩, _⟩ => ⟨vertex, chosen⟩
    | ⟨⟨.inr _, _⟩, impossible⟩ => False.elim impossible
  backward value := ⟨⟨.inl value.val, value.property⟩, True.intro⟩
  left_inverse := by
    rintro ⟨⟨vertex, chosen⟩, marked⟩
    cases vertex with
    | inl _ => rfl
    | inr _ => exact False.elim marked
  right_inverse _ := rfl

def sumInvariantSelectedRightLabels (first : LabelIso V V) (second : LabelIso W W)
    (left : InvariantPredicate first) (right : InvariantPredicate second) :
    LabelIso
      {vertex : {vertex : Sum V W // (markedOrbitSumPredicate first second left right).val vertex} //
        ¬ (sumLeftInvariantMark first second).val vertex.val}
      {vertex : W // right.val vertex} where
  forward value := match value with
    | ⟨⟨.inl _, _⟩, impossible⟩ => False.elim (impossible True.intro)
    | ⟨⟨.inr vertex, chosen⟩, _⟩ => ⟨vertex, chosen⟩
  backward value := ⟨⟨.inr value.val, value.property⟩, fun impossible => impossible⟩
  left_inverse := by
    rintro ⟨⟨vertex, chosen⟩, unmarked⟩
    cases vertex with
    | inl _ => exact False.elim (unmarked True.intro)
    | inr _ => rfl
  right_inverse _ := rfl

theorem sum_invariant_selected_left_commutes (first : LabelIso V V) (second : LabelIso W W)
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (vertex : {vertex : {vertex : Sum V W // (markedOrbitSumPredicate first second left right).val vertex} //
      (sumLeftInvariantMark first second).val vertex.val}) :
    (sumInvariantSelectedLeftLabels first second left right).forward
      ((invariantSubsetPermutation
        (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
        (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
          (sumLeftInvariantMark first second))).forward vertex) =
      (invariantSubsetPermutation first left).forward ((sumInvariantSelectedLeftLabels first second left right).forward vertex) := by
  rcases vertex with ⟨⟨vertex, chosen⟩, marked⟩
  cases vertex with
  | inl _ => rfl
  | inr _ => exact False.elim marked

theorem sum_invariant_selected_right_commutes (first : LabelIso V V) (second : LabelIso W W)
    (left : InvariantPredicate first) (right : InvariantPredicate second)
    (vertex : {vertex : {vertex : Sum V W // (markedOrbitSumPredicate first second left right).val vertex} //
      ¬ (sumLeftInvariantMark first second).val vertex.val}) :
    (sumInvariantSelectedRightLabels first second left right).forward
      ((invariantSubsetPermutation
        (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
        (complementInvariantPredicate
          (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
          (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
            (sumLeftInvariantMark first second)))).forward vertex) =
      (invariantSubsetPermutation second right).forward ((sumInvariantSelectedRightLabels first second left right).forward vertex) := by
  rcases vertex with ⟨⟨vertex, chosen⟩, unmarked⟩
  cases vertex with
  | inl _ => exact False.elim (unmarked True.intro)
  | inr _ => rfl

theorem sum_invariant_selected_marked_inventory (leftVertices : FiniteListing V) (rightVertices : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (left : InvariantPredicate first) (right : InvariantPredicate second) :
    (actualMarkedNumericProfile
      (subtypeListing (sumListing leftVertices rightVertices) (markedOrbitSumPredicate first second left right).val)
      (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
      (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
        (sumLeftInvariantMark first second))).multiplicity =
      PermutationOrbitInventory (subtypeListing leftVertices left.val) (invariantSubsetPermutation first left) :=
  permutation_orbit_inventory_relabel
    (subtypeListing (subtypeListing (sumListing leftVertices rightVertices) (markedOrbitSumPredicate first second left right).val)
      (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
        (sumLeftInvariantMark first second)).val)
    (subtypeListing leftVertices left.val) (sumInvariantSelectedLeftLabels first second left right)
    (invariantSubsetPermutation
      (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
      (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
        (sumLeftInvariantMark first second)))
    (invariantSubsetPermutation first left) (sum_invariant_selected_left_commutes first second left right)

theorem sum_invariant_selected_unmarked_inventory (leftVertices : FiniteListing V) (rightVertices : FiniteListing W)
    (first : LabelIso V V) (second : LabelIso W W) (left : InvariantPredicate first) (right : InvariantPredicate second) :
    (actualUnmarkedNumericProfile
      (subtypeListing (sumListing leftVertices rightVertices) (markedOrbitSumPredicate first second left right).val)
      (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
      (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
        (sumLeftInvariantMark first second))).multiplicity =
      PermutationOrbitInventory (subtypeListing rightVertices right.val) (invariantSubsetPermutation second right) :=
  permutation_orbit_inventory_relabel
    (subtypeListing (subtypeListing (sumListing leftVertices rightVertices) (markedOrbitSumPredicate first second left right).val)
      (fun vertex => ¬ (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
        (sumLeftInvariantMark first second)).val vertex))
    (subtypeListing rightVertices right.val) (sumInvariantSelectedRightLabels first second left right)
    (invariantSubsetPermutation
      (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
      (complementInvariantPredicate
        (invariantSubsetPermutation (first.sum second) (markedOrbitSumPredicate first second left right))
        (invariantPredicateRestriction (first.sum second) (markedOrbitSumPredicate first second left right)
          (sumLeftInvariantMark first second))))
    (invariantSubsetPermutation second right) (sum_invariant_selected_right_commutes first second left right)

end ReducibleFlow.Formal

