module
public import LayerPlainProductionCacheFuture
public import LayerNextBoundaryTransfer
public import LayerFutureSignedRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

/-- Only physical frees can provide previous-layer coverage. The
virtual return is excluded even when its historical rank is previous. -/
theorem layer_plain_no_previous_physical_source (state : LayerPlainCountState C)
    (empty : layerPlainPhysicalCohortCount state .previous = 0)
    (f : LayerPlainCountFree state)
    (physical : (layerPlainCountPlan state).ret ≠ some f) :
    ¬ (0 < (layerPlainCountPlan state).position (.inr f) ∧
      (layerPlainCountPlan state).position (.inr f) = (layerPlainCountPlan state).depth) := by
  intro previous
  have cohort := (layer_placement_cohort_previous (layerPlainCountPlan state) (.inr f)).mpr previous
  rw [layer_plain_count_free_cohort state f] at cohort
  have marker : (layerPlainCountFreeTag state f).fst.snd = false := by
    cases marked : (layerPlainCountFreeTag state f).fst.snd with
    | false => rfl
    | true => exact False.elim (physical ((layer_plain_count_free_return state f).mpr marked))
  have positive := numeric_population_index_tag_positive layerPlainMergedSourceTagListing state.populations f
  change 0 < state.populations (layerPlainCountFreeTag state f) at positive
  have tag : layerPlainCountFreeTag state f =
      ((.previous, false), (layerPlainCountFreeTag state f).snd) :=
    Prod.ext (Prod.ext cohort marker) rfl
  rw [tag] at positive
  change state.populations ((.previous, false), false) +
    state.populations ((.previous, false), true) = 0 at empty
  cases bit : (layerPlainCountFreeTag state f).snd <;> rw [bit] at positive <;> omega

/-- The actual column eligibility rules, not a stronger proxy, exclude
the virtual return from previous coverage. -/
theorem layer_next_no_physical_previous_forced (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (later : 0 < plan.depth)
    (noPrevious : ∀ f, plan.ret ≠ some f →
      ¬ (0 < plan.position (.inr f) ∧ plan.position (.inr f) = plan.depth))
    (config : LayerGoodNextConfiguration plan selected)
    (target : {node : Sum C F // selected node}) :
    LayerForcedPrevious (LayerNextProfiles plan selected target) := by
  have good := config.property target
  have notFirst : (LayerNextProfiles plan selected target).first = false := by
    simp [LayerNextProfiles, layerNextIncomingProfile, Nat.ne_of_gt later]
  rw [LayerColumnGood, notFirst] at good
  simp only [Bool.false_eq_true, if_false] at good
  rcases good.1 with forced | ⟨f, edge, previous⟩
  · exact forced
  · have eligible := (config.val target).property f edge
    exact False.elim (noPrevious f eligible.2 previous)

theorem layer_next_no_physical_previous_selects_no_free (plan : LayerPrefixPlan C F)
    (selected : Sum C F → Prop) (later : 0 < plan.depth)
    (noPrevious : ∀ f, plan.ret ≠ some f →
      ¬ (0 < plan.position (.inr f) ∧ plan.position (.inr f) = plan.depth))
    (config : LayerGoodNextConfiguration plan selected) (f : F) : ¬ selected (.inr f) := by
  intro chosen
  let target : {node : Sum C F // selected node} := ⟨.inr f, chosen⟩
  exact (layer_next_free_target_no_forced_previous plan selected target f rfl)
    (layer_next_no_physical_previous_forced plan selected later noPrevious config target)

/-- This is precisely the program's noprevf pruning condition: only
cones with a focus predecessor in the previous layer can be selected. -/
def LayerPlainUnfedSelection (state : LayerPlainCountState C)
    (selected : Sum C (LayerPlainCountFree state) → Prop) : Prop :=
  (∀ f, ¬ selected (.inr f)) ∧
    (∀ c, selected (.inl c) → ∃ a, state.focus a = some c ∧
      layerPlainCountConeCohort state a = .previous)

theorem layer_plain_production_unfed_selection (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state)
    (nonfirst : ¬ LayerPlainProductionFirst state)
    (empty : layerPlainPhysicalCohortCount state .previous = 0)
    (selected : Sum C (LayerPlainCountFree state) → Prop)
    (config : LayerGoodNextConfiguration (layerPlainCountPlan state) selected) :
    LayerPlainUnfedSelection state selected := by
  have later : 0 < (layerPlainCountPlan state).depth := by
    have notInitial : state.depth ≠ 0 := fun hit =>
      nonfirst ((layer_plain_production_first_iff state guard occupied).mpr hit)
    change 0 < state.depth
    omega
  have noPrevious := layer_plain_no_previous_physical_source state empty
  constructor
  · exact layer_next_no_physical_previous_selects_no_free _ selected later noPrevious config
  · intro c chosen
    obtain ⟨a, forced, previous⟩ := layer_next_no_physical_previous_forced
      (layerPlainCountPlan state) selected later noPrevious config ⟨.inl c, chosen⟩
    refine ⟨a, forced, ?_⟩
    change layerPlacementCohort (layerPlainCountPlan state) (.inl a) = .previous
    exact (layer_placement_cohort_previous _ _).mpr previous

/-- Invalid selections have no good next configurations. In particular,
this includes a fresh physical free and the optional return. -/
theorem layer_plain_production_unfed_configuration_impossible (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state)
    (nonfirst : ¬ LayerPlainProductionFirst state)
    (empty : layerPlainPhysicalCohortCount state .previous = 0)
    (selected : Sum C (LayerPlainCountFree state) → Prop)
    (invalid : ¬ LayerPlainUnfedSelection state selected) :
    ∀ _config : LayerGoodNextConfiguration (layerPlainCountPlan state) selected, False :=
  fun config => invalid
    (layer_plain_production_unfed_selection state guard occupied nonfirst empty selected config)

theorem layer_plain_production_unfed_good_listing_empty (cones : FiniteListing C)
    (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state)
    (nonfirst : ¬ LayerPlainProductionFirst state)
    (empty : layerPlainPhysicalCohortCount state .previous = 0)
    (selected : Sum C (LayerPlainCountFree state) → Prop)
    (invalid : ¬ LayerPlainUnfedSelection state selected) :
    (layerGoodConfigurationListing (layerNextTargetListing cones (layerPlainCountFreeListing state) selected)
      (layerPlainCountFreeListing state) (LayerNextProfiles (layerPlainCountPlan state) selected)).elements = [] := by
  cases shape : (layerGoodConfigurationListing (layerNextTargetListing cones (layerPlainCountFreeListing state) selected)
    (layerPlainCountFreeListing state) (LayerNextProfiles (layerPlainCountPlan state) selected)).elements with
  | nil => rfl
  | cons config rest =>
    exact False.elim
      (layer_plain_production_unfed_configuration_impossible state guard occupied nonfirst empty selected invalid config)

/-- Pruning is valid for the complete signed contribution with an
arbitrary continuation weight, not merely its unweighted count. -/
theorem layer_plain_production_unfed_signed_zero (cones : FiniteListing C)
    (state : LayerPlainCountState C)
    (guard : LayerNumericPlainPopulationGuard state.populations)
    (occupied : LayerPlainCountOccupied state)
    (nonfirst : ¬ LayerPlainProductionFirst state)
    (empty : layerPlainPhysicalCohortCount state .previous = 0)
    (selected : LayerNextSelection (layerPlainCountPlan state))
    (invalid : ¬ LayerPlainUnfedSelection state selected.val)
    (weight : LayerIncomingConfiguration (LayerNextProfiles (layerPlainCountPlan state) selected.val) → Int) :
    layerNextSignedRowsSum cones (layerPlainCountFreeListing state) (layerPlainCountPlan state) selected weight = 0 := by
  rw [layer_next_signed_rows_sum_good,
    layer_plain_production_unfed_good_listing_empty cones state guard occupied nonfirst empty selected.val invalid]
  rfl

end ReducibleFlow.Formal

