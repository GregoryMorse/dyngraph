module
public import ElevenBareRingPackages

/-! Full signed block packet: the closed eleven-class arithmetic is
joined to the original physical block population, without supplying a
native state, expected count, dictionary or successful caller. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- All five ordinary fields, including the negative incidence term. -/
theorem bare_block_terms_original (bound : Nat) (positive : 0<bound) :
    ElectionAVBlockTermsModels
      (fun first second=>first=electionRationalCycleObservation second.fst)
      (bareBlockTerms bound) (electionElevenExecutedBareRMTTerms bound) := by
  exact election_AV_block_ENTIRE_actual_L_plus_R_plus_M_minus_RM_ALL_five_outputs_model_BOTH_WORD_columns
    (bare_cycle_ordinary_model bound)
    cX (bareLetter 2) (bareExchange bound (bareIteration bound (bound+3)))
    (cSet bound (bareIteration bound (bound+3) .c)) (cSet bound (bareIteration bound (bound+3) .d))
    (bareRingRun bound (barePromoted bound (barePrimitive bound (bareIteration bound (bound+3)))) bound cZero)
    (electionRMTRingRawBoundaryMonomial 1 1,electionRationalCycleOne)
    (electionRMTRingRawBoundaryMonomial 2 1,[]) (electionMOriginalExchangeBodyDual bound)
    (electionMSourceGenuineMCBodyDual bound) (electionMSourceGenuineMDBodyDual bound)
    (electionElevenExecutedBareRing bound)
    (bareIteration bound (bound+3)) (barePrimitive bound (bareIteration bound (bound+3)))
    (electionRMOriginalSeriesBodyDual bound) (electionRMOriginalTruePrimitiveBodyDual bound)
    (bare_letter_bridge 1) (bare_letter_bridge 2) (bare_exchange_body bound positive)
    (bare_closed_multiset_body bound positive true) (bare_closed_multiset_body bound positive false)
    (bare_ring_original_body bound positive) (bare_closed_series_body bound positive)
    (bare_closed_primitive_body bound positive)

/-- Literal all-root biconnected block graphs fixed by the given action. -/
def bareBlockPhysicalCount {V : Type} (action : LabelIso V V) : Nat :=
  Nat.card {graph : {edges : V→V→Prop // ElectionOriginalProperBlockCondition edges} //
    transportedRelation action graph.val=graph.val}

def bareBlockCoefficient (bound : Nat) (profile : NumericCycleProfile) : Rat :=
  (bareBlockTerms bound).total (fun word=>if word=unrestrictedCycleProfileWord profile then 1 else 0)

theorem bare_block_physical_count (profile : NumericCycleProfile) :
    bareBlockPhysicalCount (numericCycleProfilePermutation profile)=electionRMTNumericOriginalBlockCount profile := by
  exact (native_card_eq_nat_card
    ⟨electionRMTOriginalPhysicalFixedGraphListing (numericCycleProfileVertexListing profile)
      (numericCycleProfilePermutation profile)⟩).symm.trans
    (election_rmt_global_EULER_ENTIRE_EVERY_numeric_profile_original_BLOCK_count profile)

theorem bare_block_coefficient (bound : Nat) (positive : 0<bound) (profile : NumericCycleProfile) :
    bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount (numericCycleProfilePermutation profile) : Int)
          (numericCycleCentralizerFactor profile) else 0 := by
  unfold bareBlockCoefficient
  rw [(bare_block_terms_original bound positive).2.2.2.2]
  have unique : electionRationalCycleUnique (electionElevenExecutedBareRMTTerms bound).total.fst :=
    election_rational_cycle_ENTIRE_add_unique bound _
  rw [election_rational_cycle_ENTIRE_observation_actual_get _ unique,bare_block_physical_count]
  exact election_eleven_RMT_ENTIRE_actual_executed_BOTH_BARE_BLOCK_getters_ARE_complete_original_PHYSICAL_GRAPH_counts
    bound positive false profile

theorem bare_block_normalization {V : Type} (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile) (same : PermutationOrbitInventory vertices action=profile.multiplicity)
    (bound : Nat) (positive : 0<bound) : bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount action : Int) (numericCycleCentralizerFactor profile) else 0 := by
  have counted : bareBlockPhysicalCount action=electionRMTNumericOriginalBlockCount profile := by
    exact (native_card_eq_nat_card ⟨electionRMTOriginalPhysicalFixedGraphListing vertices action⟩).symm.trans
      ((election_rmt_global_EULER_ENTIRE_ALL_original_fixed_BLOCK_count_IS_numeric_RMT vertices action).trans
        (election_rmt_global_EULER_ENTIRE_numeric_original_BLOCK_inventory_invariant
          (actualPermutationNumericProfile vertices action) profile
          ((actual_permutation_numeric_profile_inventory vertices action).trans same)))
  rw [bare_block_coefficient bound positive,bare_block_physical_count,counted]

structure BareBlockSpecification : Prop where
  series : BareGraphSpecification
  normalization : ∀ (V : Type) (vertices : FiniteListing V) (action : LabelIso V V)
    (profile : NumericCycleProfile), PermutationOrbitInventory vertices action=profile.multiplicity →
    ∀ bound, 0<bound → bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount action : Int) (numericCycleCentralizerFactor profile) else 0
  coefficient : ∀ bound, 0<bound → ∀ profile, bareBlockCoefficient bound profile=
      if numericCycleProfileWeight profile≤bound then
        mkRat (bareBlockPhysicalCount (numericCycleProfilePermutation profile) : Int)
          (numericCycleCentralizerFactor profile) else 0
  compatible : ∀ first last, 0<first → 0<last → ∀ profile,
    numericCycleProfileWeight profile≤first → numericCycleProfileWeight profile≤last →
      bareBlockCoefficient first profile=bareBlockCoefficient last profile

theorem bare_block_package : BareBlockSpecification := by
  refine ⟨bare_graph_package,fun _=>bare_block_normalization,bare_block_coefficient,?_⟩
  intro first last firstPositive lastPositive profile left right
  rw [bare_block_coefficient first firstPositive,bare_block_coefficient last lastPositive,
    ite_eq_left left,ite_eq_left right]

end ReducibleFlow.Statement
