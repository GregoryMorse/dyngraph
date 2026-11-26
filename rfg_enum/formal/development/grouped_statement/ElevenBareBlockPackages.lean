module
public import ElevenBareBlockModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- Generic arithmetic observation, before any graph family is supplied. -/
theorem bare_cycle_ops_model (bound : Nat) : ElectionAVNetworkDualOpsModels
    (bareCycleOps bound) (electionRMTRingBodySourceTableOps bound)
    (fun first second=>first=electionRationalCycleObservation second) := by
  constructor
  · exact c_zero_bridge
  · exact c_one_bridge
  · intro first last rest tail same related
    have rows : rest=tail.map electionRationalCycleObservation := by
      induction related with
      | nil=>rfl
      | @cons a b xs ys head related ih=>rw [head,ih];rfl
    change cAdd bound (first::rest)=_
    rw [same,rows]
    exact c_add_bridge bound (last::tail)
  · intro first last same scalar
    change cScale bound scalar first=_
    rw [same]
    exact c_scale_bridge bound scalar last
  · intro a b c d first last
    change cMul bound a b=_
    rw [first,last]
    exact c_mul_bridge bound c d

/-- Closed S values are the actual ordinary body ports at the same cutoff. -/
theorem bare_closed_series_body (bound : Nat) (positive : 0<bound) (q : BareClass) :
    bareIteration bound (bound+3) q=
      electionRationalCycleObservation (electionRMOriginalSeriesBodyDual bound q).fst := by
  have source : bareIteration bound (bound+3) q=electionRationalCycleObservation
      (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator q)) :=
    bare_iteration_original bound positive q
  exact source.trans (funext
    (election_M_rooted_ENTIRE_original_S_BODY_ordinary_IS_genuine_UNFUELLED_native_ALL_WORDS bound q)).symm

/-- The closed P update is the genuine nonpromoted physical primitive. -/
theorem bare_closed_primitive_source (bound : Nat) (positive : 0<bound) (q : BareClass) :
    barePrimitive bound (bareIteration bound (bound+3)) q=
      electionRationalCycleObservation (electionRMOriginalBarePSource q bound) := by
  have series : bareIteration bound (bound+3)=bareObservation (electionElevenBareOriginalSeries bound) :=
    funext (bare_iteration_original bound positive)
  rw [series,bare_primitive_bridge]
  cases q <;> rfl

theorem bare_closed_primitive_body (bound : Nat) (positive : 0<bound) (q : BareClass) :
    barePrimitive bound (bareIteration bound (bound+3)) q=
      electionRationalCycleObservation (electionRMOriginalTruePrimitiveBodyDual bound q).fst := by
  exact (bare_closed_primitive_source bound positive q).trans (funext
    (election_RM_production_ENTIRE_TRUE_P_BODY_N_plus_ONE_projection_ALL_WORDS bound q))

/-- Both complete C/D multisets, including every higher Adams term. -/
theorem bare_closed_multiset_body (bound : Nat) (positive : 0<bound) (isC : Bool) :
    cSet bound (bareIteration bound (bound+3) (if isC then .c else .d))=
      electionRationalCycleObservation
        (if isC then (electionMSourceGenuineMCBodyDual bound).fst else (electionMSourceGenuineMDBodyDual bound).fst) := by
  have source : bareIteration bound (bound+3) (if isC then .c else .d)=electionRationalCycleObservation
      (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator (if isC then .c else .d))) :=
    bare_iteration_original bound positive _
  rw [source,c_set_bridge]
  exact (funext (election_M_rooted_ENTIRE_BOTH_shifted_MC_MD_BODY_ordinary_ARE_genuine_MSET_of_original_UNFUELLED_S
    bound isC)).symm

theorem bare_letter_bridge (period : Nat) :
    bareLetter period=electionRationalCycleObservation (electionRMTRingRawBoundaryMonomial period 1) := by
  funext observe
  simp [bareLetter,electionRMTRingRawBoundaryMonomial,electionRationalCycleObservation]

/-- Only the ordinary column is projected here. The original pointed
column and its independent fixed-hole proof remain in the supporting corpus. -/
theorem bare_cycle_ordinary_model (bound : Nat) : ElectionAVNetworkDualOpsModels
    (bareCycleOps bound) (electionAVNetworkCycleDualOps bound)
    (fun first second=>first=electionRationalCycleObservation second.fst) := by
  constructor
  · exact c_zero_bridge
  · exact c_one_bridge
  · intro first last rest tail same related
    have rows : rest=tail.map (fun value=>electionRationalCycleObservation value.fst) := by
      induction related with
      | nil=>rfl
      | @cons a b xs ys head related ih=>rw [head,ih];rfl
    change cAdd bound (first::rest)=electionRationalCycleObservation
      (electionRationalCycleAdd bound (last.fst::tail.map Prod.fst))
    rw [same,rows]
    simpa only [List.map_cons,List.map_map,Function.comp_def] using
      c_add_bridge bound (last.fst::tail.map Prod.fst)
  · intro first last same scalar
    change cScale bound scalar first=_
    rw [same]
    exact c_scale_bridge bound scalar last.fst
  · intro a b c d first last
    change cMul bound a b=_
    rw [first,last]
    exact c_mul_bridge bound c.fst d.fst

theorem bare_closed_pgood_body (bound : Nat) (positive : 0<bound) :
    electionAVBlockLiteralPGood (bareCycleOps bound) (bareIteration bound (bound+3))
      (cSet bound (bareIteration bound (bound+3) .c)) (cSet bound (bareIteration bound (bound+3) .d))=
      electionRationalCycleObservation (electionMSourceGenuinePGoodBodyDual bound).fst := by
  exact election_AV_block_ENTIRE_actual_PGOOD_formula_ALL_WORD_dual_models
    (bare_cycle_ordinary_model bound) _ _ (bare_closed_series_body bound positive) _ _ _ _
    (bare_closed_multiset_body bound positive true) (bare_closed_multiset_body bound positive false)

theorem bare_closed_sp_body (bound : Nat) (positive : 0<bound) :
    electionAVBlockLiteralSP (bareCycleOps bound) (bareIteration bound (bound+3))
      (barePrimitive bound (bareIteration bound (bound+3)))=
      electionRationalCycleObservation (electionAVBlockLiteralSP (electionAVNetworkCycleDualOps bound)
        (electionRMOriginalSeriesBodyDual bound) (electionRMOriginalTruePrimitiveBodyDual bound)).fst := by
  exact election_AV_block_ENTIRE_actual_TWELVE_SP_products_ALL_WORD_dual_models
    (bare_cycle_ordinary_model bound) _ _ _ _ (bare_closed_series_body bound positive)
      (bare_closed_primitive_body bound positive)

theorem bare_exchange_body (bound : Nat) (positive : 0<bound) :
    bareExchange bound (bareIteration bound (bound+3))=
      electionRationalCycleObservation (electionMOriginalExchangeBodyDual bound).fst := by
  have c : bareIteration bound (bound+3) .c=electionRationalCycleObservation
      (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .c)) :=
    bare_iteration_original bound positive .c
  have d : bareIteration bound (bound+3) .d=electionRationalCycleObservation
      (electionRMTNativeIndexComponent bound (electionOriginalNumericSResidualSourceEvaluator .d)) :=
    bare_iteration_original bound positive .d
  unfold bareExchange
  rw [c,d]
  simp only [bare_letter_bridge,c_adams_bridge,c_set_bridge,c_one_bridge,
    c_add_pair,c_add_triple,c_scale_bridge,c_mul_bridge]
  rfl

end ReducibleFlow.Statement
