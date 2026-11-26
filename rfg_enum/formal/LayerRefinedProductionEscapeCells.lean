module
public import LayerRefinedProductionCacheValidity
public import IntegerSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

open Classical

def layerRefinedProductionEscapeSplit (degree total : Nat) (shot : Bool) (picked : Nat) :
    LayerRefinedProductionClasses :=
  [((degree, shot), total - picked), ((degree + 1, shot), picked)]

def layerRefinedProductionEscapeForced (total : Nat) (shot : Bool) :
    LayerRefinedProductionClasses := [((1, shot), total)]

/-- A degree-zero physical source must take its own exit. Otherwise
each source independently chooses the exit bit, with binomial weight. -/
def layerRefinedProductionEscapeClassTable (degree total : Nat) (shot : Bool) :
    FiniteWeightedTable LayerRefinedProductionClassKey :=
  if degree = 0 then [((layerRefinedProductionEscapeForced total shot, 0), 1)] else
    (finListing (total + 1)).elements.map (fun picked =>
      ((layerRefinedProductionEscapeSplit degree total shot picked.val, 0),
        (Binomial total picked.val : Int)))

abbrev LayerRefinedProductionEscapeChoice : Nat → Nat → Type
  | 0, _ => PUnit
  | _ + 1, total => Fin total → Prop

noncomputable def layerRefinedProductionEscapeChoiceListing :
    (degree total : Nat) → FiniteListing (LayerRefinedProductionEscapeChoice degree total)
  | 0, _ => {
      elements := [PUnit.unit]
      nodup := by simp
      complete := by intro item; cases item; simp }
  | _ + 1, total => predicateListing (finListing total).elements (finListing total).complete

noncomputable def layerRefinedProductionEscapeChoiceKey :
    (degree total : Nat) → (shot : Bool) →
      LayerRefinedProductionEscapeChoice degree total → LayerRefinedProductionClassKey
  | 0, total, shot, _ => (layerRefinedProductionEscapeForced total shot, 0)
  | degree + 1, total, shot, chosen =>
      (layerRefinedProductionEscapeSplit (degree + 1) total shot
        (selectionSize (finListing total).elements chosen), 0)

noncomputable def layerRefinedProductionEscapeChoiceHistogram :
    (degree total : Nat) → (shot : Bool) →
      LayerRefinedProductionEscapeChoice degree total → (Nat × Bool) → Nat
  | 0, total, shot, _ =>
      fun output => selectionSize (finListing total).elements (fun _ => (1, shot) = output)
  | degree + 1, total, shot, chosen =>
      fun output => selectionSize (finListing total).elements
        (fun source => (if chosen source then (degree + 1 + 1, shot) else (degree + 1, shot)) = output)

theorem layer_refined_production_escape_split_total (degree total : Nat) (shot : Bool)
    (picked : Nat) (bounded : picked ≤ total) :
    layerRefinedProductionClassTotal (layerRefinedProductionEscapeSplit degree total shot picked) = total := by
  simp only [layerRefinedProductionEscapeSplit, layerRefinedProductionClassTotal,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  omega

theorem layer_refined_production_escape_split_shots (degree total : Nat) (shot : Bool)
    (picked : Nat) (bounded : picked ≤ total) :
    layerRefinedProductionClassShots (layerRefinedProductionEscapeSplit degree total shot picked) =
      bitValue shot * total := by
  cases shot <;>
    simp [layerRefinedProductionEscapeSplit, layerRefinedProductionClassShots, bitValue]
  omega

/-- Literal per-source exit choices have exactly the numerical split
histogram, including the forced degree-zero case. -/
theorem layer_refined_production_escape_choice_histogram (degree total : Nat) (shot : Bool)
    (choice : LayerRefinedProductionEscapeChoice degree total) :
    layerRefinedProductionClassHistogram (layerRefinedProductionEscapeChoiceKey degree total shot choice).fst =
      layerRefinedProductionEscapeChoiceHistogram degree total shot choice := by
  classical
  funext output
  cases degree with
  | zero =>
    simp only [layerRefinedProductionEscapeChoiceKey, layerRefinedProductionEscapeChoiceHistogram,
      layerRefinedProductionEscapeForced, layerRefinedProductionClassHistogram,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    by_cases same : (1, shot) = output
    · simp only [selectionSize, same, decide_true, if_true]
      have all : (finListing total).elements.filter (fun _ => true) = (finListing total).elements :=
        List.filter_eq_self.mpr (fun _ _ => rfl)
      rw [all, fin_listing_length]
    · simp only [selectionSize, same, decide_false, if_false]
      have none : (finListing total).elements.filter (fun _ => false) = [] :=
        List.filter_eq_nil_iff.mpr (fun _ _ => by simp)
      rw [none]
      rfl
  | succ degree =>
    simp only [layerRefinedProductionEscapeChoiceKey, layerRefinedProductionEscapeChoiceHistogram,
      layerRefinedProductionEscapeSplit, layerRefinedProductionClassHistogram,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have counted := selection_size_boolean_choice (finListing total) choice
      ((degree + 1, shot) = output) ((degree + 1 + 1, shot) = output)
    rw [fin_listing_length] at counted
    have tests : (fun source : Fin total =>
        (if choice source then (degree + 1 + 1, shot) else (degree + 1, shot)) = output) =
        (fun source => if choice source then (degree + 1 + 1, shot) = output else (degree + 1, shot) = output) := by
      funext source
      apply propext
      by_cases picked : choice source <;> simp [picked]
    rw [tests]
    by_cases before : (degree + 1, shot) = output <;>
      by_cases after : (degree + 1 + 1, shot) = output <;>
        simpa only [before, after, if_true, if_false] using counted.symm

/-- Universal one-class terminal bridge: every independent literal
exit choice is counted, not a selected representative or fitted weight. -/
theorem layer_refined_production_escape_class_literal_sum (degree total : Nat) (shot : Bool)
    (observe : LayerRefinedProductionClassKey → Int) :
    ((layerRefinedProductionEscapeChoiceListing degree total).elements.map (fun choice =>
      observe (layerRefinedProductionEscapeChoiceKey degree total shot choice))).sum =
      weightedTableObservation (layerRefinedProductionEscapeClassTable degree total shot) observe := by
  classical
  cases degree with
  | zero =>
    simp [layerRefinedProductionEscapeChoiceListing, layerRefinedProductionEscapeChoiceKey,
      layerRefinedProductionEscapeClassTable, weightedTableObservation]
  | succ degree =>
    simp only [layerRefinedProductionEscapeChoiceListing, layerRefinedProductionEscapeChoiceKey,
      layerRefinedProductionEscapeClassTable, Nat.succ_ne_zero, if_false]
    have counted := subset_integer_size_sum (finListing total)
      (fun picked => observe (layerRefinedProductionEscapeSplit (degree + 1) total shot picked, 0))
    rw [fin_listing_length] at counted
    simp only [predicateListing, listingFromCover,
      uniqueList_eq_of_nodup (predicateCandidates_nodup (finListing total).nodup)]
    refine counted.trans ?_
    simp only [IntPrefixSum, weightedTableObservation, List.map_map, Function.comp_def]

theorem layer_refined_production_escape_class_support (degree total : Nat) (shot : Bool) :
    WeightedTableKeyProperty (fun key =>
      layerRefinedProductionClassTotal key.fst = total ∧
        layerRefinedProductionClassShots key.fst = bitValue shot * total ∧ key.snd = 0)
      (layerRefinedProductionEscapeClassTable degree total shot) := by
  intro entry member
  by_cases zero : degree = 0
  · rw [layerRefinedProductionEscapeClassTable, if_pos zero] at member
    have same := List.mem_singleton.mp member
    subst entry
    simp [layerRefinedProductionEscapeForced, layerRefinedProductionClassTotal,
      layerRefinedProductionClassShots]
  · rw [layerRefinedProductionEscapeClassTable, if_neg zero] at member
    obtain ⟨picked, _, same⟩ := List.mem_map.mp member
    subst entry
    have bounded := Nat.le_of_lt_succ picked.isLt
    exact ⟨layer_refined_production_escape_split_total degree total shot picked.val bounded,
      layer_refined_production_escape_split_shots degree total shot picked.val bounded, rfl⟩

end ReducibleFlow.Formal

