module
public import CiSourceRowTotals
public import PointedRootReachUnlabeledSource

@[expose] public section

/-! Literal _unlabeled_ogf factorial normalization of ACTUAL CI rows.
The entire native CI product maps to the ordinary rational Cauchy product. -/
namespace ReducibleFlow.Formal

def ciSourceOrdinaryCoefficient (data : List GgfWordTable) (n : Nat) : Rat :=
  mkRat (ciSourceRowTotal (data.getD n [])) (Factorial n)

theorem ci_source_unlabeled_ogf_getter (data : List GgfWordTable) (n : Nat) (bounded : n < data.length) :
    (unlabeledOgfSource data).getD n 0 = ciSourceOrdinaryCoefficient data n :=
  unlabeled_ogf_source_whole_getter data n bounded

theorem ci_source_normalized_integer_series (data : List GgfWordTable) :
    normalizeExponentialSeries (fun n => ciSourceRowTotal (data.getD n [])) = ciSourceOrdinaryCoefficient data := rfl

theorem ci_source_row_convolution_exponential_product (left right : List GgfWordTable) (n : Nat) :
    ciSourceRowConvolution left right n = exponentialSeriesProduct
      (fun i => ciSourceRowTotal (left.getD i [])) (fun i => ciSourceRowTotal (right.getD i [])) n := by
  unfold ciSourceRowConvolution exponentialSeriesProduct IntPrefixSum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  simp only [Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]

theorem ci_source_ordinary_native_product (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) :
    ciSourceOrdinaryCoefficient (ciSourceMultiply left right) n =
      rationalSeriesProduct (ciSourceOrdinaryCoefficient left) (ciSourceOrdinaryCoefficient right) n := by
  have normalized := congrFun (normalized_series_product
    (fun i => ciSourceRowTotal (left.getD i [])) (fun i => ciSourceRowTotal (right.getD i []))) n
  have integer := (ci_source_multiply_native_whole_row_total left right n bounded).trans
    (ci_source_row_convolution_exponential_product left right n)
  exact (congrArg (fun value : Int => mkRat value (Factorial n)) integer).trans normalized

theorem ci_source_unlabeled_ogf_native_product (left right : List GgfWordTable) (n : Nat)
    (bounded : n < min left.length right.length) :
    (unlabeledOgfSource (ciSourceMultiply left right)).getD n 0 =
      rationalSeriesProduct (ciSourceOrdinaryCoefficient left) (ciSourceOrdinaryCoefficient right) n :=
  (ci_source_unlabeled_ogf_getter _ n (by rw [ci_source_multiply_length]; exact bounded)).trans
    (ci_source_ordinary_native_product left right n bounded)

end ReducibleFlow.Formal

