module
public import ExpandedMassHistograms

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

/-- Cartesian enumeration of multiplicities, with the repeated-value
tuple and product-binomial multiplicity emitted at every leaf. -/
def histogramChoiceRows : List (Nat × Nat) → List (List Nat × Nat)
  | [] => [([], 1)]
  | (mass, available) :: rows =>
      (List.finRange (available + 1)).flatMap (fun selected =>
        (histogramChoiceRows rows).map (fun rest =>
          (List.replicate selected.val mass ++ rest.fst,
            Binomial available selected.val * rest.snd)))

def histogramDefaultCounts (available : C → Nat) : ∀ c, Fin (available c + 1) :=
  fun _ => ⟨0, Nat.zero_lt_succ _⟩

def histogramChoiceVectors [DecidableEq C] (available : C → Nat) (labels : List C) :
    List (∀ c, Fin (available c + 1)) :=
  piCandidates (fun c => List.finRange (available c + 1)) (histogramDefaultCounts available) labels

def histogramVectorMultiplicity (labels : List C) (available : C → Nat)
    (counts : ∀ c, Fin (available c + 1)) : Int :=
  (labels.map (fun c => (Binomial (available c) (counts c).val : Int))).prod

def histogramChoiceVectorListing [DecidableEq C] (available : C → Nat) (labels : FiniteListing C) :
    FiniteListing (∀ c, Fin (available c + 1)) where
  elements := histogramChoiceVectors available labels.elements
  nodup := piCandidates_nodup _ _ labels.nodup (fun _ => finRange_nodup _)
  complete counts := by
    obtain ⟨found, member, agrees⟩ := piCandidates_cover
      (fun c => List.finRange (available c + 1)) (histogramDefaultCounts available)
      (fun _ _ => by simp) labels.elements counts
    have same : found = counts := funext (fun c => agrees c (labels.complete c))
    exact same ▸ member

theorem expand_histogram_pi_set [DecidableEq C] (available mass : C → Nat)
    (counts : ∀ c, Fin (available c + 1)) (c : C) (selected : Fin (available c + 1))
    (labels : List C) (fresh : c ∉ labels) :
    expandMassHistogram (c :: labels) mass (fun x => (piSet counts c selected x).val) =
      List.replicate selected.val (mass c) ++
        expandMassHistogram labels mass (fun x => (counts x).val) := by
  unfold expandMassHistogram
  rw [List.flatMap_cons]
  change List.replicate (piSet counts c selected c).val (mass c) ++
    labels.flatMap (fun x => List.replicate (piSet counts c selected x).val (mass x)) = _
  rw [pi_set_at]
  apply congrArg (fun rest => List.replicate selected.val (mass c) ++ rest)
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro x member
  rw [pi_set_other counts c selected x (fun same => fresh (same ▸ member))]

theorem histogram_multiplicity_pi_set [DecidableEq C] (available : C → Nat)
    (counts : ∀ c, Fin (available c + 1)) (c : C) (selected : Fin (available c + 1))
    (labels : List C) (fresh : c ∉ labels) :
    histogramVectorMultiplicity (c :: labels) available (piSet counts c selected) =
      (Binomial (available c) selected.val : Int) * histogramVectorMultiplicity labels available counts :=
  pi_set_weight_product_integer (fun x (count : Fin (available x + 1)) =>
    (Binomial (available x) count.val : Int)) counts c selected fresh

/-- The concrete Cartesian-product generator enumerates precisely the
finite histogram vector sum; it neither drops nor repeats a vector. -/
theorem histogram_choice_rows_sum [DecidableEq C] (available mass : C → Nat)
    {labels : List C} (nodup : labels.Nodup) (value : List Nat → Int) :
    ((histogramChoiceVectors available labels).map (fun counts =>
      histogramVectorMultiplicity labels available counts *
        value (expandMassHistogram labels mass (fun c => (counts c).val)))).sum =
      ((histogramChoiceRows (labels.map (fun c => (mass c, available c)))).map
        (fun choice => (choice.snd : Int) * value choice.fst)).sum := by
  induction labels generalizing value with
  | nil => simp only [histogramChoiceVectors, piCandidates, histogramVectorMultiplicity,
      expandMassHistogram, List.map_nil, List.prod_nil, List.flatMap_nil, histogramChoiceRows,
      List.map_cons, List.sum_cons, List.sum_nil, Int.one_mul, Int.add_zero, Int.natCast_one]
  | cons c labels ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nodup
    let choices := histogramChoiceVectors available labels
    let selections := List.finRange (available c + 1)
    let rows := histogramChoiceRows (labels.map (fun x => (mass x, available x)))
    let weight : (∀ x, Fin (available x + 1)) → Fin (available c + 1) → Int :=
      fun counts selected => (Binomial (available c) selected.val : Int) *
        histogramVectorMultiplicity labels available counts *
          value (List.replicate selected.val (mass c) ++
            expandMassHistogram labels mass (fun x => (counts x).val))
    have expanded :
        ((histogramChoiceVectors available (c :: labels)).map (fun counts =>
          histogramVectorMultiplicity (c :: labels) available counts *
            value (expandMassHistogram (c :: labels) mass (fun x => (counts x).val)))).sum =
          (choices.map (fun counts => (selections.map (weight counts)).sum)).sum := by
      change (((choices.flatMap (fun counts => selections.map (fun selected => piSet counts c selected))).map
        (fun counts => histogramVectorMultiplicity (c :: labels) available counts *
          value (expandMassHistogram (c :: labels) mass (fun x => (counts x).val))))).sum = _
      rw [flat_map_weight_sum_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro counts _
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro selected _
      simp only [Function.comp_apply]
      rw [histogram_multiplicity_pi_set available counts c selected labels fresh,
        expand_histogram_pi_set available mass counts c selected labels fresh]
    rw [expanded, sum_map_exchange_integer choices selections weight]
    change (selections.map (fun selected => (choices.map (fun counts => weight counts selected)).sum)).sum =
      (((selections.flatMap (fun selected => rows.map (fun rest =>
        (List.replicate selected.val (mass c) ++ rest.fst,
          Binomial (available c) selected.val * rest.snd)))).map
        (fun choice => (choice.snd : Int) * value choice.fst))).sum
    rw [flat_map_weight_sum_integer]
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have recursive := ih tail (fun state => value (List.replicate selected.val (mass c) ++ state))
    unfold weight
    have factors : (choices.map (fun counts => (Binomial (available c) selected.val : Int) *
        histogramVectorMultiplicity labels available counts *
          value (List.replicate selected.val (mass c) ++
            expandMassHistogram labels mass (fun x => (counts x).val)))).sum =
      (Binomial (available c) selected.val : Int) *
        (choices.map (fun counts => histogramVectorMultiplicity labels available counts *
          value (List.replicate selected.val (mass c) ++
            expandMassHistogram labels mass (fun x => (counts x).val)))).sum := by
      rw [← sum_map_mul_left_integer]
      apply congrArg List.sum
      apply List.map_congr_left
      intro counts _
      exact Int.mul_assoc _ _ _
    rw [factors, recursive, ← sum_map_mul_left_integer, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro rest _
    simp only [Function.comp_apply, Int.natCast_mul, Int.mul_assoc]

end ReducibleFlow.Formal

