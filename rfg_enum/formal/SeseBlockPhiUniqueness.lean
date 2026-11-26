module
public import SeseBlockPhiComposition
public import UnpointedNormalForms

@[expose] public section

/-! Actual proper blocks strictly shrink. The original integer EGF system
has a unique causal solution with a terminating coefficient evaluator.
Efficient cached production and exact assigned-entry interfaces remain separate. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem sese_proper_partition_fiber_strict_descent (vertices : FiniteListing V) {h : V}
    (partition : PointedPartition V h) (q : SeseProperPartitionAtom partition) :
    0 < (sesePartitionFiberListing vertices partition q.val).elements.length ∧
      (sesePartitionFiberListing vertices partition q.val).elements.length < vertices.elements.length := by
  classical
  constructor
  · exact finite_listing_positive (sesePartitionFiberListing vertices partition q.val)
      (sesePartitionBlockHeader partition q.val)
  · rw [sesePartitionFiberListing, subtypeListing_length]
    have strict := filtered_length_strict (xs := vertices.elements) (P := fun _ => True)
      (Q := fun x => sesePartitionLabel partition x = q.val) (fun _ _ => True.intro)
      ⟨h, vertices.complete h, True.intro, fun same => q.property same.symm⟩
    have mask : (fun x => @decide (sesePartitionLabel partition x = q.val) (Classical.propDecidable _)) =
        (fun x => decide (sesePartitionLabel partition x = q.val)) := by
      funext x
      exact congrArg (@decide (sesePartitionLabel partition x = q.val)) (Subsingleton.elim _ _)
    rw [mask] at strict
    have all : (vertices.elements.filter (fun _ => true)) = vertices.elements :=
      List.filter_eq_self.mpr (fun _ _ => rfl)
    simp only [decide_true] at strict
    rw [all] at strict
    exact strict

theorem sese_extracted_phi_block_strict_descent (vertices : FiniteListing V) {h : V}
    (block : SeseFixedHeaderBlock V h)
    (q : SeseProperPartitionAtom (extractSeseBlockPhiAssembly vertices block).fst) :
    0 < (sesePartitionFiberListing vertices (extractSeseBlockPhiAssembly vertices block).fst q.val).elements.length ∧
      (sesePartitionFiberListing vertices (extractSeseBlockPhiAssembly vertices block).fst q.val).elements.length <
        vertices.elements.length :=
  sese_proper_partition_fiber_strict_descent vertices (extractSeseBlockPhiAssembly vertices block).fst q

def sesePhiCoefficientOperator (series : IntegerSeries) : IntegerSeries :=
  exponentialSeriesCompose returnCoefficientCount series

theorem sese_phi_coefficient_operator_causal : SeriesCausal sesePhiCoefficientOperator := by
  intro n first second same
  unfold sesePhiCoefficientOperator exponentialSeriesCompose
  apply congrArg List.sum
  exact List.map_congr_left (fun b _ => congrArg (fun value => value * returnCoefficientCount b.val)
    (integer_bell_table_prefix n b.val first second same))

def seseNativeBlockSeries : IntegerSeries :=
  solveShiftedSeries sesePhiCoefficientOperator (fun n => (n : Int))

def seseNativeVallRootedSeries : IntegerSeries :=
  exponentialSeriesCompose flatSeriesCount seseNativeBlockSeries

theorem sese_native_block_series_equation :
    seseNativeBlockSeries = seriesShift (sesePhiCoefficientOperator seseNativeBlockSeries) := by
  funext n
  cases n with
  | zero => exact shifted_series_zero _ _
  | succ n => exact shifted_series_equation _ _ sese_phi_coefficient_operator_causal n

theorem sese_block_phi_solution_unique (series : IntegerSeries)
    (equation : series = seriesShift (sesePhiCoefficientOperator series)) :
    series = seseNativeBlockSeries := by
  have zero : series 0 = 0 := congrFun equation 0
  exact shifted_series_unique _ _ sese_phi_coefficient_operator_causal series zero
    (fun n => congrFun equation (n + 1))

theorem sese_original_block_series_native : seseBlockSeries = seseNativeBlockSeries :=
  sese_block_phi_solution_unique seseBlockSeries sese_block_phi_native_outer_identity

theorem sese_original_vall_series_native : everywhereRootedSeries = seseNativeVallRootedSeries := by
  rw [sese_original_native_flat_composition, sese_original_block_series_native]
  rfl

def SeseVallCoefficientSystem (blocks vall : IntegerSeries) : Prop :=
  blocks = seriesShift (sesePhiCoefficientOperator blocks) ∧
    vall = exponentialSeriesCompose flatSeriesCount blocks

theorem sese_vall_coefficient_system_native :
    SeseVallCoefficientSystem seseNativeBlockSeries seseNativeVallRootedSeries :=
  ⟨sese_native_block_series_equation, rfl⟩

theorem sese_vall_coefficient_system_original :
    SeseVallCoefficientSystem seseBlockSeries everywhereRootedSeries :=
  ⟨sese_block_phi_native_outer_identity, sese_original_native_flat_composition⟩

theorem sese_vall_coefficient_system_unique (blocks vall : IntegerSeries)
    (system : SeseVallCoefficientSystem blocks vall) :
    blocks = seseNativeBlockSeries ∧ vall = seseNativeVallRootedSeries := by
  have blockEqual := sese_block_phi_solution_unique blocks system.1
  exact ⟨blockEqual, system.2.trans (congrArg (exponentialSeriesCompose flatSeriesCount) blockEqual)⟩

theorem sese_native_block_whole_count (n : Nat) :
    seseNativeBlockSeries n = (SeseBlockNumber n : Int) :=
  (congrFun sese_original_block_series_native n).symm

theorem sese_native_vall_whole_count (n : Nat) :
    seseNativeVallRootedSeries n = (EverywhereStrongNumber (n + 1) : Int) :=
  (congrFun sese_original_vall_series_native n).symm

theorem sese_native_block_nonnegative (n : Nat) : 0 ≤ seseNativeBlockSeries n := by
  rw [sese_native_block_whole_count]
  exact Int.natCast_nonneg _

theorem sese_native_vall_nonnegative (n : Nat) : 0 ≤ seseNativeVallRootedSeries n := by
  rw [sese_native_vall_whole_count]
  exact Int.natCast_nonneg _

end ReducibleFlow.Formal

