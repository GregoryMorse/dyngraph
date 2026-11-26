module
public import LayerPlainProductionCacheTransition
public import LayerFreshSelectionRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u} {F : Type}

open Classical

theorem layer_plain_physical_unplaced_tag_iff (plan : LayerPrefixPlan C F)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old) (f : F) :
    layerFreeCohortValueTag plan (fun g => layerDegreePositiveBit (old.degree g)) f =
      ((.unplaced, false), false) ↔ LayerFreshAllowed plan f := by
  constructor
  · intro named
    have cohort := congrArg (fun tag => tag.fst.fst) named
    have marked := congrArg (fun tag => tag.fst.snd) named
    change layerPlacementCohort plan (.inr f) = .unplaced at cohort
    change decide (plan.ret = some f) = false at marked
    exact ⟨(layer_placement_cohort_unplaced plan (.inr f)).mp cohort,
      of_decide_eq_false marked⟩
  · intro allowed
    have cohort := (layer_placement_cohort_unplaced plan (.inr f)).mpr allowed.1
    have zero := (valid f (Or.inl allowed.1)).1
    simp [layerFreeCohortValueTag, layerFreeCohortTag, layerDegreePositiveBit,
      cohort, allowed.2, zero]

theorem layer_plain_production_unplaced_selection_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) :
    (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical =
      selectionSize frees.elements (LayerFreshAllowed plan) := by
  change (tagFiberListing frees
    (layerFreeCohortValueTag plan (fun f => layerDegreePositiveBit (old.degree f)))
      ((.unplaced, false), false)).elements.length = _
  change (subtypeListing frees (fun f =>
    layerFreeCohortValueTag plan (fun g => layerDegreePositiveBit (old.degree g)) f =
      ((.unplaced, false), false))).elements.length = _
  rw [selection_size_listing]
  have predicates : (fun f =>
      layerFreeCohortValueTag plan (fun g => layerDegreePositiveBit (old.degree g)) f =
        ((.unplaced, false), false)) = LayerFreshAllowed plan :=
    funext (fun f => propext (layer_plain_physical_unplaced_tag_iff plan old valid f))
  rw [predicates]

theorem layer_plain_selected_fresh_tag_iff (plan : LayerPrefixPlan C F)
    (selected : LayerNextSelection plan) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (f : F) :
    layerCurrentPlainClass plan selected.val old f = ((.unplaced, false), (false, true)) ↔
      LayerRegimeFreshAllowed plan selected f := by
  constructor
  · intro named
    have marked := congrArg (fun tag => tag.fst.snd) named
    have chosen := congrArg (fun tag => tag.snd.snd) named
    change decide (plan.ret = some f) = false at marked
    change decide (selected.val (.inr f)) = true at chosen
    exact ⟨of_decide_eq_true chosen, of_decide_eq_false marked⟩
  · intro allowed
    have position := selected.property.1 (.inr f) allowed.1
    have cohort := (layer_placement_cohort_unplaced plan (.inr f)).mpr position
    have zero := (valid f (Or.inl position)).1
    simp [layerCurrentPlainClass, layerFreeCohortTag, layerDegreePositiveBit,
      cohort, allowed.1, allowed.2, zero]

theorem layer_plain_production_fresh_regime_count (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old) :
    layerPlainRawPopulation frees plan selected.val old ((.unplaced, false), (false, true)) =
      (layerRegimeFreshListing frees plan selected).elements.length := by
  change (subtypeListing frees (fun f =>
    layerCurrentPlainClass plan selected.val old f = ((.unplaced, false), (false, true)))).elements.length = _
  have predicates : (fun f =>
      layerCurrentPlainClass plan selected.val old f = ((.unplaced, false), (false, true))) =
        LayerRegimeFreshAllowed plan selected :=
    funext (fun f => propext (layer_plain_selected_fresh_tag_iff plan selected old valid f))
  rw [predicates]
  rfl

theorem layer_fresh_selected_count_regime (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan) :
    layerFreshSelectedCount frees plan selected.val =
      (layerRegimeFreshListing frees plan selected).elements.length := by
  have contained : ∀ f, LayerRegimeFreshAllowed plan selected f → LayerFreshAllowed plan f :=
    fun f allowed => ⟨selected.property.1 (.inr f) allowed.1, allowed.2⟩
  have predicates : (fun f : LayerFreshVertex plan => selected.val (.inr f.val)) =
      subsetRestriction (LayerFreshAllowed plan) (LayerRegimeFreshAllowed plan selected) := by
    funext f
    exact propext ⟨fun hit => ⟨hit, f.property.2⟩, fun hit => hit.1⟩
  unfold layerFreshSelectedCount
  rw [predicates]
  change selectionSize (subtypeListing frees (LayerFreshAllowed plan)).elements
    (subsetRestriction (LayerFreshAllowed plan) (LayerRegimeFreshAllowed plan selected)) = _
  rw [contained_selection_size frees contained]
  exact (layer_regime_fresh_listing_count frees plan selected).symm

/-- Both entries of the production binomial coefficient are obtained
from the actual source cache and selected source population. -/
theorem layer_fresh_selection_production_binomial (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (old : LayerTrackedValues F) (valid : LayerIdleSourceCounterInvariant plan old) :
    finiteCardinality ⟨layerFreshSelectionFamilyListing cones frees plan selected⟩ =
      Binomial (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical
        (layerPlainRawPopulation frees plan selected.val old ((.unplaced, false), (false, true))) := by
  rw [layer_fresh_selection_family_count cones frees plan selected,
    layer_plain_production_unplaced_selection_count frees plan old valid,
    layer_plain_production_fresh_regime_count frees plan selected old valid,
    layer_fresh_selected_count_regime]

/-- The complete successor uses the literal production u count.
The outer key set is still the finite image of legal labeled selections;
this theorem does not yet replace it by the rectangular executable loop. -/
theorem layer_future_plain_production_binomial_successor (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (old : LayerTrackedValues F)
    (valid : LayerIdleSourceCounterInvariant plan old) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones frees (layers + 1) plan old key =
      ((layerFreshSelectionClassListing cones frees plan).elements.map (fun classIndex =>
        (Binomial (layerPlainProductionCacheData (layerPlainCountStateOfPlan frees plan old)).unplacedPhysical
          classIndex.val.snd : Int) *
            layerFreshSelectionPlainFuture cones frees layers plan old key classIndex)).sum := by
  rw [layer_plain_production_unplaced_selection_count frees plan old valid]
  exact layer_future_plain_fresh_selection_successor cones frees layers plan old valid key

end ReducibleFlow.Formal

