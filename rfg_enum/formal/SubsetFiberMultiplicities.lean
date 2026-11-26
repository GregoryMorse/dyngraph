module
public import MassAssemblyRecurrence
public import IntegerSubsetGrouping

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {C : Type w}

open Classical

def splitFiberPredicate (tag : V → C) (allowed : V → Prop) (c : C) : TagFiber tag c → Prop :=
  fun v => allowed v.val

def joinFiberPredicate (tag : V → C) (parts : ∀ c, TagFiber tag c → Prop) : V → Prop :=
  fun v => parts (tag v) ⟨v, rfl⟩

theorem join_split_fiber_predicate (tag : V → C) (allowed : V → Prop) :
    joinFiberPredicate tag (splitFiberPredicate tag allowed) = allowed := rfl

theorem split_join_fiber_predicate (tag : V → C) (parts : ∀ c, TagFiber tag c → Prop) :
    splitFiberPredicate tag (joinFiberPredicate tag parts) = parts := by
  funext c v
  rcases v with ⟨v, same⟩
  cases same
  rfl

def fiberPredicateLabels (tag : V → C) : LabelIso (V → Prop) (∀ c, TagFiber tag c → Prop) :=
  ⟨splitFiberPredicate tag, joinFiberPredicate tag, join_split_fiber_predicate tag,
    split_join_fiber_predicate tag⟩

abbrev FiberSelectionVector (vertices : FiniteListing V) (tag : V → C) :=
  ∀ c, Fin ((tagFiberListing vertices tag c).elements.length + 1)

noncomputable def fiberSelectionVector (vertices : FiniteListing V) (tag : V → C)
    (allowed : V → Prop) : FiberSelectionVector vertices tag :=
  fun c => ⟨selectionSize (tagFiberListing vertices tag c).elements (splitFiberPredicate tag allowed c),
    Nat.lt_succ_of_le (selection_size_bound _ _)⟩

noncomputable def fiberSelectionVectorListing (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) : FiniteListing (FiberSelectionVector vertices tag) :=
  generalPiListing classes (fun c => finListing ((tagFiberListing vertices tag c).elements.length + 1))

theorem list_product_ones_integer {A : Type u} (labels : List A) :
    (labels.map (fun _ => (1 : Int))).prod = 1 := by
  induction labels with
  | nil => rfl
  | cons _ labels ih => simp only [List.map_cons, List.prod_cons, ih, Int.one_mul]

noncomputable def selectionSizeTag (vertices : FiniteListing V) (allowed : V → Prop) :
    Fin (vertices.elements.length + 1) :=
  ⟨selectionSize vertices.elements allowed, Nat.lt_succ_of_le (selection_size_bound _ _)⟩

theorem selection_size_tag_multiplicity (vertices : FiniteListing V)
    (selected : Fin (vertices.elements.length + 1)) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      if selectionSizeTag vertices allowed = selected then (1 : Int) else 0)).sum =
      (Binomial vertices.elements.length selected.val : Int) := by
  rw [sum_map_indicator_filter_integer, Int.mul_one]
  have masks : (fun allowed : V → Prop => decide (selectionSizeTag vertices allowed = selected)) =
      (fun allowed => decide (selectionSize vertices.elements allowed = selected.val)) := by
    funext allowed
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
  rw [masks]
  change (((uniqueList (predicateCandidates vertices.elements)).filter
    (fun allowed => decide (selectionSize vertices.elements allowed = selected.val))).length : Int) = _
  rw [uniqueList_eq_of_nodup (predicateCandidates_nodup vertices.nodup),
    predicate_candidates_size_count vertices.nodup selected.val]

/-- Group Boolean selections by the count chosen from every disjoint
label fiber. Each count vector has precisely the product of binomial
multiplicities used by the implementation's repeated-mass enumeration. -/
theorem subset_fiber_binomial_grouping (vertices : FiniteListing V) (classes : FiniteListing C)
    (tag : V → C) (value : FiberSelectionVector vertices tag → Int) :
    ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
      value (fiberSelectionVector vertices tag allowed))).sum =
      ((fiberSelectionVectorListing vertices classes tag).elements.map (fun counts =>
        (classes.elements.map (fun c =>
          (Binomial (tagFiberListing vertices tag c).elements.length (counts c).val : Int))).prod *
            value counts)).sum := by
  let predicates := fun c => predicateListing (tagFiberListing vertices tag c).elements
    (tagFiberListing vertices tag c).complete
  let choices := generalPiListing classes predicates
  let counts := fun c => finListing ((tagFiberListing vertices tag c).elements.length + 1)
  let tags := fun c => selectionSizeTag (tagFiberListing vertices tag c)
  let first : (V → Prop) → Int := fun allowed => value (fiberSelectionVector vertices tag allowed)
  let second : (∀ c, TagFiber tag c → Prop) → Int := fun parts =>
    value (fun c => tags c (parts c))
  have transported := weighted_sum_relabel_integer (predicateListing vertices.elements vertices.complete)
    choices (fiberPredicateLabels tag) first second (fun _ => rfl)
  have grouped := weighted_pi_tag_grouping_integer classes predicates counts tags
    (fun _ _ => (1 : Int)) value
  have rows : (choices.elements.map second).sum =
      (choices.elements.map (fun parts =>
        (classes.elements.map (fun _ => (1 : Int))).prod * value (fun c => tags c (parts c)))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro parts _
    rw [list_product_ones_integer, Int.one_mul]
  refine transported.trans (rows.trans (grouped.trans ?_))
  apply congrArg List.sum
  apply List.map_congr_left
  intro countVector _
  apply congrArg (fun coefficient => coefficient * value countVector)
  apply congrArg List.prod
  apply List.map_congr_left
  intro c _
  refine Eq.trans ?_ (selection_size_tag_multiplicity (tagFiberListing vertices tag c) (countVector c))
  apply congrArg List.sum
  apply List.map_congr_left
  intro allowed _
  by_cases same : selectionSizeTag (tagFiberListing vertices tag c) allowed = countVector c
  · simp only [tags, if_pos same]
  · simp only [tags, if_neg same]

end ReducibleFlow.Formal

