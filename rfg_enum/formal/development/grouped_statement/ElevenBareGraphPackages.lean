module
public import ElevenBareGraphModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem bare_prefix_bridge {V : Type} (both : Bool) (edges : V→V→Prop) (first : V) :
    barePrefix both edges first=electionOriginalBareEdgePrefix (if both then 2 else 0) edges first := by
  funext a b
  cases both <;> cases a <;> cases b <;> simp [barePrefix,electionOriginalBareEdgePrefix]

theorem bare_residual_condition_bridge {V : Type} (edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop) (q : BareClass) :
    bareResidualCondition edges q ↔ ElectionOriginalElevenGraphResidual edges q := by
  dsimp only [bareResidualCondition]
  rw [bare_prefix_bridge false edges (Sum.inl bareFirst),
    bare_prefix_bridge true edges (Sum.inl bareFirst)]
  cases q <;> rfl

theorem bare_branch_condition_bridge {V : Type} (edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop) :
    bareBranchCondition edges ↔ ElectionSPActualNonemptyParallelBranch edges := by
  change (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ↔ ((_ ∧ _ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _)
  tauto

theorem bare_pole_action_bridge {V : Type} (action : LabelIso V V) :
    barePoleAction action=electionSPPhysicalPoleActionLabels false action := by
  have equal (a b : LabelIso (Sum (Fin 2) V) (Sum (Fin 2) V))
      (forward : a.forward=b.forward) (backward : a.backward=b.backward) : a=b := by
    cases a
    cases b
    cases forward
    cases backward
    rfl
  apply equal
  · funext v; cases v <;> rfl
  · funext v; cases v <;> rfl

theorem bare_physical_population_bridge {V : Type} (action : LabelIso V V) (q : BareClass) :
    barePhysicalCount action q=Nat.card (ElectionOriginalFixedSeriesResidualGraph action q) := by
  let labels : {edges : Sum (Fin 2) V→Sum (Fin 2) V→Prop //
      bareBranchCondition edges ∧ transportedRelation (barePoleAction action) edges=edges ∧
        bareResidualCondition edges q} ≃ ElectionOriginalFixedSeriesResidualGraph action q := {
    toFun := fun graph=>⟨⟨⟨graph.val,(bare_branch_condition_bridge graph.val).mp graph.property.1⟩,
      by rw [←bare_pole_action_bridge];exact graph.property.2.1⟩,
      (bare_residual_condition_bridge graph.val q).mp graph.property.2.2⟩
    invFun := fun graph=>⟨graph.val.val.val,
      (bare_branch_condition_bridge graph.val.val.val).mpr graph.val.val.property,
      by rw [bare_pole_action_bridge];exact graph.val.property,
      (bare_residual_condition_bridge graph.val.val.val q).mpr graph.property⟩
    left_inv := fun _=>rfl
    right_inv := fun _=>rfl }
  exact Nat.card_congr labels

theorem bare_physical_count_bridge (q : BareClass) (profile : NumericCycleProfile) :
    barePhysicalCount (numericCycleProfilePermutation profile) q=
      electionOriginalNumericSResidualSourceEvaluator q profile := by
  rw [bare_physical_population_bridge]
  exact (listing_nat_card
    (electionOriginalFixedSeriesResidualGraphListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile) q)).trans
    (election_S_residual_source_ENTIRE_ALL_PROFILE_original_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE q profile)

theorem bare_graph_coefficient (bound : Nat) (positive : 0<bound)
    (q : BareClass) (profile : NumericCycleProfile) :
    bareCoefficient bound q profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount (numericCycleProfilePermutation profile) q : Int)
          (numericCycleCentralizerFactor profile) else 0 := by
  unfold bareCoefficient
  rw [bare_iteration_bridge]
  change electionRationalCycleObservation (electionElevenBareIteration bound (bound+3) q)
    (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=_
  rw [election_rational_cycle_ENTIRE_observation_actual_get _
    (election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_dictionaries_HAVE_unique_GETTERS bound q)]
  rw [bare_physical_count_bridge]
  exact election_eleven_recursion_ENTIRE_actual_N_PLUS_THREE_BARE_GETTERS_COUNT_ALL_original_S_GRAPH_profiles
    bound positive q profile

theorem bare_graph_compatible (first last : Nat) (firstPositive : 0<first) (lastPositive : 0<last)
    (q : BareClass) (profile : NumericCycleProfile)
    (left : numericCycleProfileWeight profile≤first) (right : numericCycleProfileWeight profile≤last) :
    bareCoefficient first q profile=bareCoefficient last q profile := by
  rw [bare_graph_coefficient first firstPositive,bare_graph_coefficient last lastPositive,
    ite_eq_left left,ite_eq_left right]

theorem bare_graph_normalization {V : Type} (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices action=profile.multiplicity)
    (bound : Nat) (positive : 0<bound) (q : BareClass) : bareCoefficient bound q profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (barePhysicalCount action q : Int) (numericCycleCentralizerFactor profile) else 0 := by
  have original : barePhysicalCount action q=electionOriginalNumericSResidualSourceEvaluator q profile := by
    rw [bare_physical_population_bridge]
    exact (listing_nat_card (electionOriginalFixedSeriesResidualGraphListing vertices action q)).trans
      ((election_S_residual_source_ENTIRE_ALL_original_PHYSICAL_fixed_S_GRAPH_counts_IS_genuine_UNFUELLED_SOURCE
        vertices action q).trans
        (election_S_residual_source_ENTIRE_ALL_genuine_UNFUELLED_getters_PROFILE_inventory_invariant q
          (actualPermutationNumericProfile vertices action) profile
          ((actual_permutation_numeric_profile_inventory vertices action).trans same)))
  rw [bare_graph_coefficient bound positive,bare_physical_count_bridge,original]

theorem bare_graph_package : BareGraphSpecification :=
  ⟨bare_algebra_package,fun _=>bare_graph_normalization,bare_graph_coefficient,bare_graph_compatible⟩

end ReducibleFlow.Statement
