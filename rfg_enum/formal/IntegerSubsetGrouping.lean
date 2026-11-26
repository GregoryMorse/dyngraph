module
public import SignedSubsetSieves

@[expose] public section

namespace ReducibleFlow.Formal

universe u w
variable {A : Type u} {C : Type w}

theorem sum_map_indicator_filter_integer [DecidableEq C] (labels : List A)
    (tag : A → C) (c : C) (weight : Int) :
    (labels.map (fun a => if tag a = c then weight else 0)).sum =
      ((labels.filter (fun a => decide (tag a = c))).length : Int) * weight := by
  induction labels with
  | nil => simp
  | cons a labels ih =>
    by_cases same : tag a = c
    · simp [same, ih, Int.natCast_add, Int.add_mul, Int.add_comm]
    · simp [same, ih]

theorem finite_weighted_grouping_integer [DecidableEq C] (population : List A)
    (tags : FiniteListing C) (tag : A → C) (weight : C → Int) :
    (population.map (fun a => weight (tag a))).sum =
      (tags.elements.map (fun c =>
        ((population.filter (fun a => decide (tag a = c))).length : Int) * weight c)).sum := by
  have pointwise : ∀ a, weight (tag a) =
      (tags.elements.map (fun c => if tag a = c then weight c else 0)).sum := by
    intro a
    have changeWeight : (tags.elements.map (fun c => if tag a = c then weight c else 0)) =
        tags.elements.map (fun c => if c = tag a then weight (tag a) else 0) := by
      apply List.map_congr_left
      intro c _
      by_cases same : tag a = c
      · subst c
        simp
      · simp [same, Ne.symm same]
    rw [changeWeight]
    exact (sum_map_single_integer tags.nodup (tag a) (tags.complete _) _).symm
  calc
    (population.map (fun a => weight (tag a))).sum =
        (population.map (fun a => (tags.elements.map (fun c => if tag a = c then weight c else 0)).sum)).sum :=
      congrArg List.sum (List.map_congr_left (fun a _ => pointwise a))
    _ = (tags.elements.map (fun c =>
        (population.map (fun a => if tag a = c then weight c else 0)).sum)).sum :=
      sum_map_exchange_integer population tags.elements _
    _ = _ := congrArg List.sum (List.map_congr_left (fun c _ =>
      sum_map_indicator_filter_integer population tag c (weight c)))

/-- Group complete Boolean subsets by their actual selected size.
Pascal's coefficients are their proved multiplicities. -/
theorem subset_integer_size_sum (listing : FiniteListing C) (weight : Nat → Int) :
    ((predicateCandidates listing.elements).map (fun selected =>
      weight (selectionSize listing.elements selected))).sum =
      IntPrefixSum (listing.elements.length + 1)
        (fun z => (Binomial listing.elements.length z : Int) * weight z) := by
  classical
  let tag : (C → Prop) → Fin (listing.elements.length + 1) := fun selected =>
    ⟨selectionSize listing.elements selected, Nat.lt_succ_of_le (selection_size_bound _ _)⟩
  have group := finite_weighted_grouping_integer (predicateCandidates listing.elements)
    (finListing (listing.elements.length + 1)) tag (fun z => weight z.val)
  have multiplicities : ∀ z : Fin (listing.elements.length + 1),
      ((predicateCandidates listing.elements).filter (fun selected => decide (tag selected = z))).length =
        Binomial listing.elements.length z.val := by
    intro z
    have masks : (fun selected : C → Prop => decide (tag selected = z)) =
        (fun selected => decide (selectionSize listing.elements selected = z.val)) := by
      funext selected
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      exact ⟨fun same => congrArg Fin.val same, fun same => Fin.ext same⟩
    rw [masks]
    exact predicate_candidates_size_count listing.nodup z.val
  exact group.trans (congrArg List.sum (List.map_congr_left (fun z _ => by rw [multiplicities])))

theorem list_product_constant_nat (labels : List C) (weight : Nat) :
    (labels.map (fun _ => weight)).prod = weight ^ labels.length := by
  induction labels with
  | nil => rfl
  | cons _ labels ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, ih, Nat.pow_succ, Nat.mul_comm]

end ReducibleFlow.Formal

