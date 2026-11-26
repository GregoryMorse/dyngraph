module
public import HistogramChoiceEnumeration

@[expose] public section

namespace ReducibleFlow.Formal

def uniqueMassValues : List Nat → List Nat
  | [] => []
  | w :: weights => if w ∈ uniqueMassValues weights then uniqueMassValues weights else w :: uniqueMassValues weights

theorem mem_unique_mass_values {w : Nat} (weights : List Nat) :
    w ∈ uniqueMassValues weights ↔ w ∈ weights := by
  induction weights generalizing w with
  | nil => rfl
  | cons a weights ih =>
    rw [uniqueMassValues]
    by_cases member : a ∈ uniqueMassValues weights
    · rw [if_pos member]
      have original := (ih (w := a)).mp member
      rw [ih]
      exact ⟨fun h => List.mem_cons.mpr (Or.inr h), fun h => by
        rcases List.mem_cons.mp h with same | tail
        · exact same ▸ original
        · exact tail⟩
    · rw [if_neg member]
      simp only [List.mem_cons, ih]

theorem unique_mass_values_nodup (weights : List Nat) : (uniqueMassValues weights).Nodup := by
  induction weights with
  | nil => exact List.nodup_nil
  | cons a weights ih =>
    rw [uniqueMassValues]
    by_cases member : a ∈ uniqueMassValues weights
    · rw [if_pos member]; exact ih
    · rw [if_neg member]; exact List.nodup_cons.mpr ⟨member, ih⟩

def sortedMassValues (weights : List Nat) : List Nat := sortedMassList (uniqueMassValues weights)

theorem mem_sorted_mass_values {w : Nat} (weights : List Nat) :
    w ∈ sortedMassValues weights ↔ w ∈ weights :=
  (sorted_mass_list_permutation (uniqueMassValues weights)).mem_iff.trans (mem_unique_mass_values weights)

theorem sorted_mass_values_nodup (weights : List Nat) : (sortedMassValues weights).Nodup :=
  (sorted_mass_list_permutation (uniqueMassValues weights)).symm.nodup (unique_mass_values_nodup weights)

abbrev MassValueClass (weights : List Nat) := {w : Nat // w ∈ weights}

def massValueClassListing (weights : List Nat) : FiniteListing (MassValueClass weights) where
  elements := (sortedMassValues weights).attach.map (fun w =>
    ⟨w.val, (mem_sorted_mass_values weights).mp w.property⟩)
  nodup := by
    have attached : (sortedMassValues weights).attach.Nodup := by
      apply List.Pairwise.of_map (S := fun a b : Nat => a ≠ b) Subtype.val
        (fun _ _ different same => different (congrArg Subtype.val same))
      rw [List.attach_map_subtype_val]
      exact sorted_mass_values_nodup weights
    apply nodup_map_on attached
    intro a _ b _ same
    exact Subtype.ext (congrArg (fun w : MassValueClass weights => w.val) same)
  complete w := by
    apply List.mem_map.mpr
    let representative : {w // w ∈ sortedMassValues weights} :=
      ⟨w.val, (mem_sorted_mass_values weights).mpr w.property⟩
    exact ⟨representative, List.mem_attach _ representative, rfl⟩

theorem mass_value_class_values (weights : List Nat) :
    ((massValueClassListing weights).elements.map Subtype.val) = sortedMassValues weights := by
  change (((sortedMassValues weights).attach.map _).map Subtype.val) = _
  rw [List.map_map]
  exact List.attach_map_subtype_val _

def massValueTag (weights : List Nat) (i : Fin weights.length) : MassValueClass weights :=
  ⟨weights[i.val]'i.isLt, List.getElem_mem i.isLt⟩

theorem indexed_mass_values (weights : List Nat) :
    ((finListing weights.length).elements.map (fun i => weights[i.val]'i.isLt)) = weights := by
  simp only [finListing, List.finRange, List.map_ofFn, Function.comp_def]
  exact List.ofFn_getElem

theorem mass_value_tag_fiber_size (weights : List Nat) (w : MassValueClass weights) :
    (tagFiberListing (finListing weights.length) (massValueTag weights) w).elements.length =
      weights.count w.val := by
  classical
  change (subtypeListing (finListing weights.length) (fun i => massValueTag weights i = w)).elements.length = _
  rw [selection_size_listing]
  have indicator := weighted_subtype_sum (finListing weights.length)
    (fun i => massValueTag weights i = w) (fun _ => 1)
  rw [sum_map_constant, Nat.mul_one, selection_size_listing] at indicator
  rw [indicator]
  have masks : (fun i : Fin weights.length => if massValueTag weights i = w then 1 else 0) =
      (fun i => if weights[i.val]'i.isLt = w.val then 1 else 0) := by
    funext i
    have same : massValueTag weights i = w ↔ weights[i.val]'i.isLt = w.val :=
      ⟨fun equality => congrArg Subtype.val equality, fun equality => Subtype.ext equality⟩
    by_cases equal : massValueTag weights i = w
    · rw [if_pos equal, if_pos (same.mp equal)]
    · rw [if_neg equal, if_neg (fun equality => equal (same.mpr equality))]
  rw [masks, ← list_count_map_nat_indicator, indexed_mass_values]

/-- Direct counterpart of sorted Counter(weights).items(). -/
def massCounterRows (weights : List Nat) : List (Nat × Nat) :=
  (sortedMassValues weights).map (fun w => (w, weights.count w))

def compactMassSubsetChoices (weights : List Nat) : List (List Nat × Nat) :=
  histogramChoiceRows (massCounterRows weights)

theorem mass_counter_class_rows (weights : List Nat) :
    ((massValueClassListing weights).elements.map (fun w =>
      (w.val, (tagFiberListing (finListing weights.length) (massValueTag weights) w).elements.length))) =
      massCounterRows weights := by
  have sizes : ((massValueClassListing weights).elements.map (fun w =>
      (w.val, (tagFiberListing (finListing weights.length) (massValueTag weights) w).elements.length))) =
      ((massValueClassListing weights).elements.map (fun w => (w.val, weights.count w.val))) := by
    apply List.map_congr_left
    intro w _
    rw [mass_value_tag_fiber_size weights w]
  refine sizes.trans ?_
  have values := congrArg (fun labels => labels.map (fun w => (w, weights.count w)))
    (mass_value_class_values weights)
  rw [List.map_map] at values
  exact values

/-- The executable multiset subset generator has exactly the weighted
sum of actual Boolean selections of the input positions. -/
theorem compact_mass_subset_choices_sum (weights : List Nat) (value : List Nat → Int) :
    ((predicateListing (finListing weights.length).elements (finListing weights.length).complete).elements.map
      (fun allowed => value (sortedMassList ((subtypeListing (finListing weights.length) allowed).elements.map
        (fun i => weights[i.val.val]'i.val.isLt))))).sum =
      ((compactMassSubsetChoices weights).map (fun choice =>
        (choice.snd : Int) * value (sortedMassList choice.fst))).sum := by
  classical
  let vertices := finListing weights.length
  let classes := massValueClassListing weights
  let tag := massValueTag weights
  let available := fun w => (tagFiberListing vertices tag w).elements.length
  let mass := fun w : MassValueClass weights => w.val
  let selectedValue := fun counts : FiberSelectionVector vertices tag =>
    value (histogramSelectedTuple vertices classes tag mass counts)
  let vectorWeight := fun counts : FiberSelectionVector vertices tag =>
    histogramVectorMultiplicity classes.elements available counts * selectedValue counts
  let choices := histogramChoiceVectorListing available classes
  have grouped := subset_fiber_binomial_grouping vertices classes tag selectedValue
  have actual :
      ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
        value (sortedMassList ((subtypeListing vertices allowed).elements.map
          (fun i => weights[i.val.val]'i.val.isLt))))).sum =
        ((predicateListing vertices.elements vertices.complete).elements.map (fun allowed =>
          selectedValue (fiberSelectionVector vertices tag allowed))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro allowed _
    exact congrArg value (retained_mass_histogram_sorted vertices classes tag mass allowed)
  have relabeled := weighted_sum_relabel_integer (fiberSelectionVectorListing vertices classes tag) choices
    ⟨id, id, fun _ => rfl, fun _ => rfl⟩ vectorWeight vectorWeight (fun _ => rfl)
  have enumerated := histogram_choice_rows_sum available mass classes.nodup
    (fun state => value (sortedMassList state))
  have countRows := mass_counter_class_rows weights
  rw [countRows] at enumerated
  exact actual.trans (grouped.trans (relabeled.trans enumerated))

end ReducibleFlow.Formal

