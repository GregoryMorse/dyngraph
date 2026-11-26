module
public import OeisReturnEntryExport
public import SourcePartitionSubsetGrouping

@[expose] public section

/-! All-order native query/table exports for the two literal entry families.
Integer coefficients are converted to natural counts only after their
equality to the whole source cardinalities is proved. Ordinary rational
coefficients use exactly the factorial normalization in the entry formulas.
These certificates concern mathematical evaluators, not Python execution. -/
namespace ReducibleFlow.Formal

theorem a400560_base_label_count (n : Nat) :
    (oeisHeaderBaseListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩).elements.length = n := by
  rw [oeis_header_base_label_count, fin_listing_length]
  omega

theorem a400124_return_base_label_count (n : Nat) :
    (oeisHeaderBaseListing (optionVertexListing (finListing (n + 1)))
      (some ⟨0, Nat.zero_lt_succ n⟩)).elements.length = n + 1 := by
  rw [oeis_header_base_label_count]
  change (optionListing (finListing (n + 1))).elements.length - 1 = n + 1
  rw [option_listing_size, fin_listing_length]
  omega

theorem a400124_ordinary_label_count (n : Nat) :
    (allowedLoopListing (optionVertexListing (finListing (n + 1)))
      (fun v => v = some ⟨0, Nat.zero_lt_succ n⟩ ∨ v = none)).elements.length = n := by
  rw [allowed_two_length _ _ _ (fun same => by cases same)]
  change (optionListing (finListing (n + 1))).elements.length - 2 = n
  rw [option_listing_size, fin_listing_length]
  omega

def oeisFlatNativeTau : RationalSeries := normalizeExponentialSeries flatSeriesTau

def oeisFlatNativeCoefficients : RationalSeries := rationalSeriesExp oeisFlatNativeTau

def oeisReturnNativeCoefficients : RationalSeries :=
  fun n => oeisFlatNativeCoefficients n +
    rationalUnitQuotient (rationalReturnDenominator oeisFlatNativeTau)
      (rationalReturnNumerator oeisFlatNativeTau) n

theorem oeis_actual_native_flat_tau : actualRationalFlatTau = oeisFlatNativeTau :=
  congrArg normalizeExponentialSeries actual_flat_series_unique.1

theorem oeis_native_flat_formal_system :
    RationalFlatSystem oeisFlatNativeTau oeisFlatNativeCoefficients := by
  change RationalFlatSystem oeisFlatNativeTau (rationalSeriesExp oeisFlatNativeTau)
  rw [← oeis_actual_native_flat_tau]
  exact ⟨actual_rational_flat_system.1, rfl, actual_rational_flat_system.2.2⟩

theorem oeis_native_return_denominator_unit :
    rationalReturnDenominator oeisFlatNativeTau 0 = 1 := by
  rw [← oeis_actual_native_flat_tau]
  exact actual_rational_return_denominator_unit

theorem a400560_normalized_export (n : Nat) :
    mkRat (A400560Native n : Int) (Factorial n) = oeisFlatNativeCoefficients n := by
  rw [a400560_native_export, a400560_literal_count]
  have coefficient := actual_rational_flat_coefficient n
  rw [actual_rational_flat_system.2.1, oeis_actual_native_flat_tau] at coefficient
  exact coefficient.symm

theorem a400124_normalized_export (n : Nat) :
    mkRat (A400124Native n : Int) (Factorial n) = oeisReturnNativeCoefficients n := by
  rw [a400124_native_export, a400124_literal_count, ← actual_rational_return_coefficient]
  rw [actual_rational_return_closed_form, oeis_actual_native_flat_tau]
  rfl

theorem a400560_signed_coefficient_nonnegative (n : Nat) : 0 ≤ flatSeriesCount n := by
  rw [← flat_number_coefficient_solution]
  exact Int.natCast_nonneg _

theorem a400124_signed_coefficient_nonnegative (n : Nat) : 0 ≤ returnCoefficientCount n := by
  rw [← actual_return_number_coefficient_solution]
  exact Int.natCast_nonneg _

def A400560NativeTable (K : Nat) : List Nat :=
  List.ofFn (fun i : Fin (K + 1) => A400560Native i.val)

def A400124NativeTable (K : Nat) : List Nat :=
  List.ofFn (fun i : Fin (K + 1) => A400124Native i.val)

theorem a400560_native_table_length (K : Nat) : (A400560NativeTable K).length = K + 1 :=
  List.length_ofFn

theorem a400124_native_table_length (K : Nat) : (A400124NativeTable K).length = K + 1 :=
  List.length_ofFn

theorem a400560_native_table_getter (K n : Nat) (bounded : n ≤ K) :
    (A400560NativeTable K)[n]'(by rw [a400560_native_table_length]; omega) =
      A400560EntryNumber n := by
  simp only [A400560NativeTable, List.getElem_ofFn, a400560_native_export]

theorem a400124_native_table_getter (K n : Nat) (bounded : n ≤ K) :
    (A400124NativeTable K)[n]'(by rw [a400124_native_table_length]; omega) =
      A400124EntryNumber n := by
  simp only [A400124NativeTable, List.getElem_ofFn, a400124_native_export]

theorem a400124_reference_query (n : Nat) :
    (A400124NativeTable n)[n]'(by rw [a400124_native_table_length]; omega) = A400124Native n := by
  simp only [A400124NativeTable, List.getElem_ofFn]

theorem a400560_complete_native_table (K : Nat) :
    A400560NativeTable K = List.ofFn (fun i : Fin (K + 1) => A400560EntryNumber i.val) := by
  unfold A400560NativeTable
  apply congrArg List.ofFn
  funext i
  exact a400560_native_export i.val

theorem a400124_complete_native_table (K : Nat) :
    A400124NativeTable K = List.ofFn (fun i : Fin (K + 1) => A400124EntryNumber i.val) := by
  unfold A400124NativeTable
  apply congrArg List.ofFn
  funext i
  exact a400124_native_export i.val

end ReducibleFlow.Formal

