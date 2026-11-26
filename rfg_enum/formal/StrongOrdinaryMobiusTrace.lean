module
public import LogCiOrdinaryTrace

@[expose] public section

/-! The genuine entire Strong profile-class trace equals the NEGATIVE
computed Mobius/log trace of actual E, with its literal empty-zero content. -/
namespace ReducibleFlow.Formal

noncomputable def strongOrdinaryContentTrace (loops : Bool) (n : Nat) : Rat :=
  mkRat (ciSourceRowTotal (ggfProfileTable (actualStrongCiProfileSeries loops) n)) (Factorial n)

theorem neg_ci_source_whole_row_total (input : List GgfWordTable) (row : Nat) :
    ciSourceRowTotal ((negCiSource input).getD row []) = -ciSourceRowTotal (input.getD row []) := by
  rw [neg_ci_source_complete_row]
  unfold ciSourceRowTotal negCiSourceTable
  simp only [List.map_map, Function.comp_def]
  exact sum_map_neg_integer _ _

theorem neg_ci_source_ordinary_coefficient (input : List GgfWordTable) (row : Nat) :
    ciSourceOrdinaryCoefficient (negCiSource input) row = -ciSourceOrdinaryCoefficient input row := by
  unfold ciSourceOrdinaryCoefficient
  rw [neg_ci_source_whole_row_total]
  exact (Rat.neg_mkRat _ _).symm

theorem python_digraph_strong_whole_ordinary_trace (loops : Bool) (bound row : Nat) (bounded : row ≤ bound) :
    ciSourceOrdinaryCoefficient (pythonDigraphStrongSource loops bound) row = strongOrdinaryContentTrace loops row := by
  have observed := weighted_table_lookup_observation_ext _ _ (fun key =>
    (ggf_dictionary_lookup_model _ key (python_digraph_strong_source_unique loops bound row (by omega))).symm.trans
      (python_digraph_strong_whole_profile_table loops bound row (by omega) key)) (fun _ => 1)
  rw [ci_source_row_total_observation, ci_source_row_total_observation] at observed
  exact congrArg (fun value : Int => mkRat value (Factorial row)) observed

theorem strong_whole_ordinary_mobius_log_identity (loops : Bool) :
    strongOrdinaryContentTrace loops = fun n =>
      -rationalMobiusDivisorTrace (rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops))) n := by
  funext n
  rw [← python_digraph_strong_whole_ordinary_trace loops n n (Nat.le_refl _)]
  rw [pythonDigraphStrongSource, neg_ci_source_ordinary_coefficient,
    python_digraph_log_whole_ordinary_trace loops n n (Nat.le_refl _)]

theorem strong_ordinary_content_empty_zero (loops : Bool) : strongOrdinaryContentTrace loops 0 = 0 := by
  rw [strong_whole_ordinary_mobius_log_identity]
  change -(0 : Rat) = 0
  exact Rat.neg_zero

theorem python_digraph_strong_unlabeled_ogf_mobius_log_getter (loops : Bool) (bound row : Nat) (bounded : row ≤ bound) :
    (unlabeledOgfSource (pythonDigraphStrongSource loops bound)).getD row 0 =
      -rationalMobiusDivisorTrace (rationalSeriesLog (endpointOrdinaryContentTrace (endpointSignedSetContent loops))) row := by
  rw [ci_source_unlabeled_ogf_getter _ row (by rw [python_digraph_strong_source_length]; omega),
    python_digraph_strong_whole_ordinary_trace loops bound row bounded, strong_whole_ordinary_mobius_log_identity]

end ReducibleFlow.Formal

