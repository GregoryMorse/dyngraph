module
public import FiniteDAGComputedRanks
public import LayerPlainCountStateFuture

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {C : Type u}

def layerPlainCountConeCohort (state : LayerPlainCountState C) (c : C) : LayerPlacementCohort :=
  if state.conePosition c = 0 then .unplaced
  else if state.conePosition c = state.depth then .previous else .older

theorem layer_plain_count_initial_cone (state : LayerPlainCountState C)
    (initial : state.depth = 0) (c : C) : layerPlainCountConeCohort state c = .unplaced := by
  have bound := state.coneBounded c
  have zero : state.conePosition c = 0 := by omega
  simp [layerPlainCountConeCohort, zero]

/-- Every predecessor of a placed target lies in the older cohort;
assigning all older cones the same rank would therefore be invalid. -/
theorem layer_plain_count_focus_source_older (state : LayerPlainCountState C) (a c : C)
    (edge : state.focus a = some c) (active : layerPlainCountConeCohort state c ≠ .unplaced) :
    layerPlainCountConeCohort state a = .older := by
  have positive : 0 < state.conePosition c := by
    by_cases zero : state.conePosition c = 0
    · exact False.elim (active (by simp [layerPlainCountConeCohort, zero]))
    · omega
  have before := state.coneEarlier a c edge positive
  have bound := state.coneBounded c
  have sourceNonzero : state.conePosition a ≠ 0 := by omega
  have sourceNotPrevious : state.conePosition a ≠ state.depth := by omega
  simp [layerPlainCountConeCohort, sourceNonzero, sourceNotPrevious]

def layerPlainNormalizedDepth (cones : FiniteListing C) (state : LayerPlainCountState C) : Nat :=
  if state.depth = 0 then 0 else cones.elements.length + 2

theorem layer_plain_normalized_depth_initial (cones : FiniteListing C) (state : LayerPlainCountState C) :
    layerPlainNormalizedDepth cones state = 0 ↔ state.depth = 0 := by
  by_cases initial : state.depth = 0 <;> simp [layerPlainNormalizedDepth, initial]

def layerPlainNormalizedConePosition [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (c : C) : Nat :=
  match layerPlainCountConeCohort state c with
  | .unplaced => 0
  | .previous => layerPlainNormalizedDepth cones state
  | .older => finiteDAGComputedRank cones (fun a b => state.focus a = some b) c + 1

theorem layer_plain_normalized_cone_bounded [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (c : C) :
    layerPlainNormalizedConePosition cones state c ≤ layerPlainNormalizedDepth cones state := by
  by_cases initial : state.depth = 0
  · simp [layerPlainNormalizedConePosition, layer_plain_count_initial_cone state initial c]
  · have bound := finite_dag_computed_rank_bound cones state.acyclic c
    cases cohort : layerPlainCountConeCohort state c <;>
      simp only [layerPlainNormalizedConePosition, cohort, layerPlainNormalizedDepth, if_neg initial]
    · omega
    · exact Nat.le_refl _
    · omega

theorem layer_plain_normalized_cone_earlier [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (a c : C) (edge : state.focus a = some c)
    (positive : 0 < layerPlainNormalizedConePosition cones state c) :
    0 < layerPlainNormalizedConePosition cones state a ∧
      layerPlainNormalizedConePosition cones state a < layerPlainNormalizedConePosition cones state c := by
  have active : layerPlainCountConeCohort state c ≠ .unplaced := by
    intro unplaced
    simp [layerPlainNormalizedConePosition, unplaced] at positive
  have sourceOlder := layer_plain_count_focus_source_older state a c edge active
  have initial : state.depth ≠ 0 := by
    intro zero
    exact active (layer_plain_count_initial_cone state zero c)
  have sourceBound := finite_dag_computed_rank_bound cones state.acyclic a
  have rankEdge := finite_dag_computed_rank_edge cones state.acyclic edge
  cases cohort : layerPlainCountConeCohort state c with
  | unplaced => exact False.elim (active cohort)
  | previous =>
    simp only [layerPlainNormalizedConePosition, sourceOlder, cohort,
      layerPlainNormalizedDepth, if_neg initial]
    omega
  | older =>
    simp only [layerPlainNormalizedConePosition, sourceOlder, cohort]
    omega

theorem layer_plain_normalized_population_support (cones : FiniteListing C)
    (state : LayerPlainCountState C) (tag : LayerPlainMergedSourceTag) (positive : 0 < state.populations tag) :
    LayerPlainCohortDepthSupport (layerPlainNormalizedDepth cones state) tag.fst.fst := by
  have support := state.cohortSupport tag positive
  cases cohort : tag.fst.fst with
  | unplaced => trivial
  | previous =>
    rw [cohort] at support
    change 0 < state.depth at support
    have noninitial : state.depth ≠ 0 := by omega
    simp [LayerPlainCohortDepthSupport, layerPlainNormalizedDepth, noninitial]
  | older =>
    rw [cohort] at support
    change 1 < state.depth at support
    have noninitial : state.depth ≠ 0 := by omega
    simp [LayerPlainCohortDepthSupport, layerPlainNormalizedDepth, noninitial]

/-- Executable normal form depends on focus, cohort masks, phase and
the twelve populations, not on any historical cone rank. Global focus
ranks are computed by bounded numerical iteration, once per focus. -/
def layerPlainConeNormalizedState [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) : LayerPlainCountState C where
  focus := state.focus
  acyclic := state.acyclic
  depth := layerPlainNormalizedDepth cones state
  conePosition := layerPlainNormalizedConePosition cones state
  coneBounded := layer_plain_normalized_cone_bounded cones state
  coneEarlier := layer_plain_normalized_cone_earlier cones state
  populations := state.populations
  cohortSupport := layer_plain_normalized_population_support cones state
  returnBound := state.returnBound

theorem layer_plain_normalized_cone_cohort [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (c : C) :
    layerPlacementCohort (layerPlainCountPlan (layerPlainConeNormalizedState cones state)) (.inl c) =
      layerPlainCountConeCohort state c := by
  have rankBound := finite_dag_computed_rank_bound cones state.acyclic c
  by_cases initial : state.depth = 0
  · simp [layerPlacementCohort, layerPlainCountPlan, layerPlainConeNormalizedState,
      layerPlainNormalizedConePosition, layer_plain_count_initial_cone state initial c]
  · have depthPositive : 0 < layerPlainNormalizedDepth cones state := by
      simp [layerPlainNormalizedDepth, initial]
    cases cohort : layerPlainCountConeCohort state c with
    | unplaced =>
      simp [layerPlacementCohort, layerPlainCountPlan, layerPlainConeNormalizedState,
        layerPlainNormalizedConePosition, cohort]
    | previous =>
      have nonzero : layerPlainNormalizedDepth cones state ≠ 0 := by omega
      simp [layerPlacementCohort, layerPlainCountPlan, layerPlainConeNormalizedState,
        layerPlainNormalizedConePosition, cohort, nonzero]
    | older =>
      have different : finiteDAGComputedRank cones (fun a b => state.focus a = some b) c + 1 ≠
          layerPlainNormalizedDepth cones state := by
        simp only [layerPlainNormalizedDepth, if_neg initial]
        omega
      simp [layerPlacementCohort, layerPlainCountPlan, layerPlainConeNormalizedState,
        layerPlainNormalizedConePosition, cohort, different]

def layerPlainCountIdentityLabels (state : LayerPlainCountState C) :
    LabelIso (LayerPlainCountFree state) (LayerPlainCountFree state) where
  forward := id
  backward := id
  left_inverse := fun _ => rfl
  right_inverse := fun _ => rfl

theorem layer_plain_normalized_state_match [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) :
    LayerCohortStateMatch (layerPlainCountIdentityLabels state) (layerPlainCountPlan state)
      (layerPlainCountPlan (layerPlainConeNormalizedState cones state)) where
  focus := fun _ => rfl
  cohorts := by
    intro node
    cases node with
    | inl c => exact layer_plain_normalized_cone_cohort cones state c
    | inr f =>
      change layerPlacementCohort (layerPlainCountPlan (layerPlainConeNormalizedState cones state)) (.inr f) =
        layerPlacementCohort (layerPlainCountPlan state) (.inr f)
      rw [layer_plain_count_free_cohort (layerPlainConeNormalizedState cones state) f,
        layer_plain_count_free_cohort state f]
      rfl
  returnNode := fun _ => Iff.rfl
  firstLayer := layer_plain_normalized_depth_initial cones state

theorem layer_plain_normalized_values_match [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) :
    LayerPlainValuesMatch (layerPlainCountFreeListing state)
      (layerPlainCountFreeListing (layerPlainConeNormalizedState cones state))
      (layerPlainCountIdentityLabels state) (layerPlainCountValues state)
      (layerPlainCountValues (layerPlainConeNormalizedState cones state)) where
  direct := rfl
  returnDirect := rfl
  returnIndegree := rfl
  positive := fun _ => rfl

theorem layer_plain_normalized_future_lookup [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (layers : Nat) (key : Nat × Nat × Bool) :
    layerFuturePlainTable cones (layerPlainCountFreeListing state) layers
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
    layerFuturePlainTable cones (layerPlainCountFreeListing (layerPlainConeNormalizedState cones state)) layers
      (layerPlainCountPlan (layerPlainConeNormalizedState cones state))
      (layerPlainCountValues (layerPlainConeNormalizedState cones state)) key :=
  layer_plain_future_table_transport cones _ _ (layerPlainCountIdentityLabels state) layers _ _
    (layer_plain_normalized_state_match cones state) _ _ (layer_plain_normalized_values_match cones state) key

theorem layer_plain_normalized_complete_evaluation [DecidableEq C] (cones : FiniteListing C)
    (state : LayerPlainCountState C) (key : Nat × Nat × Bool) :
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing state)
      (layerPlainCountPlan state) (layerPlainCountValues state) key =
    layerFuturePlainEvaluation cones (layerPlainCountFreeListing (layerPlainConeNormalizedState cones state))
      (layerPlainCountPlan (layerPlainConeNormalizedState cones state))
      (layerPlainCountValues (layerPlainConeNormalizedState cones state)) key :=
  layer_plain_future_complete_evaluation_transport cones _ _ (layerPlainCountIdentityLabels state) _ _
    (layer_plain_normalized_state_match cones state) _ _ (layer_plain_normalized_values_match cones state) key

end ReducibleFlow.Formal

