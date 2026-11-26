module
public import StandaloneEverywhereReturn
public import OeisVallEntryExports

@[expose] public section

/-! The actual standalone block producer with its actual closed-return
callback. The already verified stored composition/cache/slice schedule is
reused with this newly proved complete Phi operand, without a callback
correctness hypothesis. -/
namespace ReducibleFlow.Formal

def standaloneEverywherePhiTable (bound : Nat) : RationalPolynomial :=
  let counts := standaloneEverywhereReturnCountTable bound
  let factorials := standaloneEverywhereFactorials bound
  (List.range (bound + 1)).map (fun b =>
    mkRat (counts.getD b 0 : Int) (factorials.getD b 0))

theorem standalone_everywhere_phi_table_models (bound : Nat) :
    RationalPolynomialModels bound (standaloneEverywherePhiTable bound) seseRationalPhi := by
  constructor
  · simp only [standaloneEverywherePhiTable, List.length_map, List.length_range]
  · intro n bounded
    unfold standaloneEverywherePhiTable rationalPolynomialRead
    rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega),
      List.getElem_map, List.getElem_range,
      standalone_everywhere_return_count_table_getter bound n bounded,
      standalone_everywhere_factorials_getter bound n bounded,
      ← a400124_native_export, a400124_normalized_export]
    exact (congrFun sese_rational_phi_closed_formula n).symm

def standaloneEverywhereBlockSeriesTable (bound : Nat) : RationalPolynomial :=
  sesePolynomialBlockIteration bound (standaloneEverywherePhiTable bound) (bound + 1)

theorem standalone_everywhere_block_series_table_models (bound : Nat) :
    RationalPolynomialModels bound (standaloneEverywhereBlockSeriesTable bound)
      seseNativeRationalBlock := by
  have iteration := sese_polynomial_block_iteration_models bound (bound + 1) _
    (standalone_everywhere_phi_table_models bound)
  constructor
  · exact iteration.1
  · intro n bounded
    exact (iteration.2 n bounded).trans
      ((sese_rational_bounded_iteration_prefix bound (bound + 1) n bounded).trans
        (sese_rational_iteration_prefix (bound + 1) n (by omega)))

def standaloneEverywhereBlockCountTable (bound : Nat) : List Nat :=
  let coefficients := standaloneEverywhereBlockSeriesTable bound
  let factorials := standaloneEverywhereFactorials bound
  (List.range (bound + 1)).map (fun n =>
    (rationalPolynomialRead coefficients n * (factorials.getD n 0 : Rat)).floor.toNat)

theorem standalone_everywhere_block_count_table_length (bound : Nat) :
    (standaloneEverywhereBlockCountTable bound).length = bound + 1 := by
  simp only [standaloneEverywhereBlockCountTable, List.length_map, List.length_range]

theorem standalone_everywhere_block_count_table_getter (bound n : Nat) (bounded : n ≤ bound) :
    (standaloneEverywhereBlockCountTable bound).getD n 0 = A400559EntryNumber n := by
  unfold standaloneEverywhereBlockCountTable
  rw [← List.getElem_eq_getD (h := by simp only [List.length_map, List.length_range]; omega),
    List.getElem_map, List.getElem_range,
    standalone_everywhere_factorials_getter bound n bounded,
    (standalone_everywhere_block_series_table_models bound).2 n bounded,
    sese_rational_block_whole_count, Rat.mul_comm, oeis_factorial_normalized_count,
    ← Rat.intCast_natCast, Rat.floor_intCast, Int.toNat_natCast]
  exact (a400559_literal_count n).symm

theorem standalone_everywhere_block_count_table_complete (bound : Nat) :
    standaloneEverywhereBlockCountTable bound = A400559NativeTable bound := by
  apply List.ext_getElem
  · rw [standalone_everywhere_block_count_table_length, a400559_native_table_length]
  · intro n first second
    have bounded : n ≤ bound := by rw [a400559_native_table_length] at second; omega
    rw [List.getElem_eq_getD 0, standalone_everywhere_block_count_table_getter bound n bounded,
      a400559_native_table_getter bound n bounded]

theorem standalone_everywhere_block_source_query (n : Nat) :
    (standaloneEverywhereBlockCountTable n).getD n 0 = A400559Native n := by
  rw [standalone_everywhere_block_count_table_getter n n (Nat.le_refl _), a400559_native_export]

theorem standalone_everywhere_return_source_query (n : Nat) :
    (standaloneEverywhereReturnCountTable n).getD n 0 = A400124Native n := by
  rw [standalone_everywhere_return_count_table_getter n n (Nat.le_refl _), a400124_native_export]

end ReducibleFlow.Formal

