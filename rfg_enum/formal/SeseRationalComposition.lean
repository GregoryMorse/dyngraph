module
public import RationalPowerComposition
public import SeseBlockPhiUniqueness
public import OeisFlatReturnExportTables

@[expose] public section

/-! Original ordinary rational C=x Phi(C) and Vall=Flat(C), with unique
solutions among arbitrary rational series. These are actual source-count
series; integer-valued or finite-prefix candidate restrictions are absent. -/
namespace ReducibleFlow.Formal

def seseRationalPhi : RationalSeries := normalizeExponentialSeries returnCoefficientCount
def seseRationalFlat : RationalSeries := normalizeExponentialSeries flatSeriesCount
def seseNativeRationalBlock : RationalSeries := normalizeExponentialSeries seseNativeBlockSeries
def seseNativeRationalVall : RationalSeries := normalizeExponentialSeries seseNativeVallRootedSeries

noncomputable def seseOriginalRationalBlock : RationalSeries := normalizeExponentialSeries seseBlockSeries
noncomputable def seseOriginalRationalVall : RationalSeries := normalizeExponentialSeries everywhereRootedSeries

theorem sese_rational_phi_actual : seseRationalPhi = actualRationalReturnLeaf :=
  congrArg normalizeExponentialSeries (funext actual_return_number_coefficient_solution).symm

theorem sese_rational_phi_closed_formula : seseRationalPhi = oeisReturnNativeCoefficients := by
  rw [sese_rational_phi_actual, actual_rational_return_closed_form, oeis_actual_native_flat_tau]
  rfl

theorem sese_rational_flat_closed_formula : seseRationalFlat = oeisFlatNativeCoefficients :=
  normalized_series_exp flatSeriesTau

theorem sese_native_rational_block_zero : seseNativeRationalBlock 0 = 0 := by
  have zero : seseNativeBlockSeries 0 = 0 := congrFun sese_native_block_series_equation 0
  simp only [seseNativeRationalBlock, normalizeExponentialSeries, zero, Rat.zero_mkRat]

theorem sese_native_rational_block_equation :
    seseNativeRationalBlock = rationalSeriesShift (rationalSeriesCompose seseRationalPhi seseNativeRationalBlock) := by
  have normalized := congrArg normalizeExponentialSeries sese_native_block_series_equation
  have zero : seseNativeBlockSeries 0 = 0 := congrFun sese_native_block_series_equation 0
  change normalizeExponentialSeries seseNativeBlockSeries = normalizeExponentialSeries
    (seriesShift (exponentialSeriesCompose returnCoefficientCount seseNativeBlockSeries)) at normalized
  rw [normalized_series_shift, normalized_series_composition _ _ zero] at normalized
  exact normalized

theorem sese_native_rational_vall_equation :
    seseNativeRationalVall = rationalSeriesCompose seseRationalFlat seseNativeRationalBlock := by
  have zero : seseNativeBlockSeries 0 = 0 := congrFun sese_native_block_series_equation 0
  exact normalized_series_composition flatSeriesCount seseNativeBlockSeries zero

theorem sese_original_rational_block_native : seseOriginalRationalBlock = seseNativeRationalBlock :=
  congrArg normalizeExponentialSeries sese_original_block_series_native

theorem sese_original_rational_vall_native : seseOriginalRationalVall = seseNativeRationalVall :=
  congrArg normalizeExponentialSeries sese_original_vall_series_native

theorem sese_original_rational_block_equation :
    seseOriginalRationalBlock =
      rationalSeriesShift (rationalSeriesCompose actualRationalReturnLeaf seseOriginalRationalBlock) := by
  rw [sese_original_rational_block_native, ← sese_rational_phi_actual]
  exact sese_native_rational_block_equation

theorem sese_original_rational_vall_equation :
    seseOriginalRationalVall = rationalSeriesCompose (normalizeExponentialSeries flatGraphSeries)
      seseOriginalRationalBlock := by
  rw [seseOriginalRationalVall, seseOriginalRationalBlock, sese_original_series_composition_all]
  exact normalized_series_composition flatGraphSeries seseBlockSeries sese_block_series_zero

theorem sese_rational_block_unique (candidate : RationalSeries)
    (equation : candidate = rationalSeriesShift (rationalSeriesCompose seseRationalPhi candidate)) :
    candidate = seseNativeRationalBlock := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      exact (congrFun equation 0).trans sese_native_rational_block_zero.symm
    | succ n =>
      have first := congrFun equation (n + 1)
      have second := congrFun sese_native_rational_block_equation (n + 1)
      change candidate (n + 1) = rationalSeriesCompose seseRationalPhi candidate n at first
      change seseNativeRationalBlock (n + 1) = rationalSeriesCompose seseRationalPhi seseNativeRationalBlock n at second
      exact first.trans ((rational_compose_prefix n _ _ _ (fun j bounded => ih j (by omega))).trans second.symm)

def SeseRationalCoefficientSystem (blocks vall : RationalSeries) : Prop :=
  blocks = rationalSeriesShift (rationalSeriesCompose seseRationalPhi blocks) ∧
    vall = rationalSeriesCompose seseRationalFlat blocks

theorem sese_rational_coefficient_system_solution :
    SeseRationalCoefficientSystem seseNativeRationalBlock seseNativeRationalVall :=
  ⟨sese_native_rational_block_equation, sese_native_rational_vall_equation⟩

theorem sese_rational_coefficient_system_unique (blocks vall : RationalSeries)
    (system : SeseRationalCoefficientSystem blocks vall) :
    blocks = seseNativeRationalBlock ∧ vall = seseNativeRationalVall := by
  have equal := sese_rational_block_unique blocks system.1
  exact ⟨equal, system.2.trans (congrArg (rationalSeriesCompose seseRationalFlat) equal)
    |>.trans sese_native_rational_vall_equation.symm⟩

theorem sese_rational_block_whole_count (n : Nat) :
    seseNativeRationalBlock n = mkRat (SeseBlockNumber n : Int) (Factorial n) := by
  unfold seseNativeRationalBlock normalizeExponentialSeries
  rw [sese_native_block_whole_count]

theorem sese_rational_vall_whole_count (n : Nat) :
    seseNativeRationalVall n = mkRat (EverywhereStrongNumber (n + 1) : Int) (Factorial n) := by
  unfold seseNativeRationalVall normalizeExponentialSeries
  rw [sese_native_vall_whole_count]

end ReducibleFlow.Formal

