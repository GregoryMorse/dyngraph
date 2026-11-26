module
public import ProgramModels
public import CountingPackages

@[expose] public section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
universe u

theorem program_sum_eq (terms : List (CachedIntExpr A)) : programSum terms=cachedListSum terms := by
  induction terms with
  | nil => rfl
  | cons first rest ih => simp only [programSum,cachedListSum,ih]
theorem program_prefix_eq (n : Nat) (term : Nat → CachedIntExpr A) :
    programPrefix n term=cachedPrefixSum n term := by
  rw [programPrefix,program_sum_eq]
  rfl
theorem program_expression_eq (address : LabeledTableAddress) : programExpression address=labeledTableExpression address := by
  cases address with
  | binomial n k => cases n <;> cases k <;> rfl
  | dyadic n => cases n <;> rfl
  | strong n => cases n with
    | zero => rfl
    | succ n => cases n <;> simp only [programExpression,labeledTableExpression,programStrong,labeledStrongExpression,program_prefix_eq] <;> rfl
  | blocks n k => cases n <;> cases k <;> simp only [programExpression,labeledTableExpression,programBlock,labeledBlockExpression,program_prefix_eq] <;> rfl
  | acyclic n k => simp only [programExpression,labeledTableExpression,programDag,labeledAcyclicExpression,program_prefix_eq,AlternatingSign]
  | reachable a n k => simp only [programExpression,labeledTableExpression,programReach,labeledReachableExpression,program_prefix_eq]
  | marked u v k => simp only [programExpression,labeledTableExpression,programMarked,labeledMarkedExpression,program_prefix_eq,AlternatingSign]
  | markedReachable a u v k => simp only [programExpression,labeledTableExpression,programMarkedReach,labeledMarkedReachableExpression,program_prefix_eq]
  | source n => cases n <;> simp only [programExpression,labeledTableExpression,programSource,labeledSourceExpression,program_prefix_eq] <;> rfl
  | rooted n => cases n <;> rfl
theorem program_within_eq (N : Nat) (address : LabeledTableAddress) : programWithin N address=LabeledTableWithin N address := by
  cases address <;> rfl
theorem program_rank_eq (N : Nat) (address : LabeledTableAddress) : programRank N address=labeledTableRank N address := by
  cases address <;> rfl
theorem program_raw_eq (N : Nat) : programRawCells N=labeledTableRawCells N := by rfl
theorem program_cells_eq (N : Nat) : programCells N=labeledTableOrderedCells N := by
  simp only [programCells,labeledTableOrderedCells,labeledTableCells,program_raw_eq,program_within_eq,program_rank_eq]
theorem program_store_eq (values : LabeledTableAddress → Int) (address : LabeledTableAddress) (value : Int) :
    programStore values address value=cachedStore values address value := by
  have injective : Function.Injective programAddressKey := by
    intro first second same
    cases first <;> cases second <;> simp_all [programAddressKey]
  funext target
  have same : programAddressKey target=programAddressKey address ↔ target=address :=
    ⟨fun equal => injective equal,congrArg programAddressKey⟩
  simp only [programStore,cachedStore,propext same]
theorem program_run_eq (cells : List LabeledTableAddress) (values : LabeledTableAddress → Int) :
    programRun cells values=executeCachedExpressions labeledTableExpression cells values := by
  induction cells generalizing values with
  | nil => rfl
  | cons target rest ih => rw [programRun,executeCachedExpressions,program_expression_eq,program_store_eq,ih]
theorem program_cache_eq (N : Nat) : programCache N=labeledTableCache N := by
  rw [programCache,program_run_eq,program_cells_eq]
  rfl
theorem program_operations_eq (N : Nat) : programOperations N=labeledTableArithmeticWork N := by
  simp only [programOperations,labeledTableArithmeticWork,cachedProgramOperations,program_cells_eq,program_expression_eq]
theorem program_operand_values_eq {Address : Type u} (values : Address → Int) (expression : CachedIntExpr Address) :
    programOperandValues values expression=expression.intermediates values := by
  induction expression with
  | literal value => rfl
  | read address => rfl
  | add first second left right => simp only [programOperandValues,CachedIntExpr.recOn,CachedIntExpr.intermediates,←left,←right]
  | sub first second left right => simp only [programOperandValues,CachedIntExpr.recOn,CachedIntExpr.intermediates,←left,←right]
  | mul first second left right => simp only [programOperandValues,CachedIntExpr.recOn,CachedIntExpr.intermediates,←left,←right]
theorem program_intermediates_eq (cells : List LabeledTableAddress) (values : LabeledTableAddress → Int) :
    programIntermediates cells values=cachedExecutionIntermediates labeledTableExpression cells values := by
  induction cells generalizing values with
  | nil => rfl
  | cons target rest ih => rw [programIntermediates,cachedExecutionIntermediates,program_expression_eq,program_operand_values_eq,program_store_eq,ih]
theorem program_bits_eq (N : Nat) : programBits N=labeledTableOperandBits N := by
  simp only [programBits,labeledTableOperandBits,labeledOperandScale,Nat.mul_assoc]
theorem program_package : ProgramSpecification := by
  constructor
  · intro N n positive bounded
    rw [program_cache_eq,strongRoot_eq_native]
    exact labeled_table_cached_strong_count N n positive bounded
  · intro N n bounded
    rw [program_cache_eq,source_eq_native]
    exact labeled_table_cached_source_count N n bounded
  · intro N n bounded
    rw [program_cache_eq,rooted_eq_native]
    exact labeled_table_cached_rooted_count N n bounded
  · intro N
    rw [program_operations_eq]
    exact labeled_table_arithmetic_work_bound N
  · intro N positive value member
    rw [program_intermediates_eq,program_cells_eq] at member
    rw [program_bits_eq]
    exact labeled_cached_operand_bit_bound N positive value member
  · intro N
    rw [program_bits_eq]
    exact labeled_table_operand_bits_quadratic N
  · intro M growth dominates monotone scales N positive
    have nodes := labeled_table_charged_nodes_bound N
    rw [cached_program_charged_nodes] at nodes
    have bits := monotone (labeled_operand_bits_relative_bound N positive)
    have scaled := scales (N*N) (Nat.mul_pos positive positive)
    have widths := Nat.pow_le_pow_left (show N+1≤2*N by omega) 7
    rw [Nat.mul_pow] at widths
    have charged := Nat.mul_le_mul (Nat.mul_le_mul_right 8 nodes) (Nat.le_trans bits scaled)
    have polynomial : (220*(2^7*N^7)*8)*(growth*M (N*N))=(225280*growth)*(N^7*M (N*N)) := by
      change (220*(128*N^7)*8)*(growth*M (N*N))=((220*128*8)*growth)*(N^7*M (N*N))
      ac_rfl
    unfold programBitCharge
    rw [program_operations_eq,program_cells_eq,program_bits_eq]
    change (2*labeledTableArithmeticWork N+2*(labeledTableOrderedCells N).length)*8*M (labeledTableOperandBits N)≤_
    have expanded := Nat.mul_le_mul_right (8*(growth*M (N*N))) (Nat.mul_le_mul_left 220 widths)
    calc
      (2*labeledTableArithmeticWork N+2*(labeledTableOrderedCells N).length)*8*M (labeledTableOperandBits N)
          ≤ (220*(N+1)^7*8)*(growth*M (N*N)) := charged
      _ ≤ (220*(2^7*N^7)*8)*(growth*M (N*N)) := by simpa only [Nat.mul_assoc] using expanded
      _ = _ := polynomial

#print axioms program_package
theorem programmed_reach_eq (a n k : Nat) : programmedReach a n k=RegionReachablePoolAssemblyNumber a n k := by
  unfold programmedReach
  rw [program_cache_eq,labeled_table_cache_exact (a+n+k+1) (by omega) (.reachable a n k)]
  · change (RegionReachablePoolAssemblyNumber a n k : Int).toNat=_
    exact Int.toNat_natCast _
  · simp only [LabeledTableWithin]
    omega
theorem executable_labeled_package : ProgramSpecification ∧
    ∃ T F, SinkSpecification programmedReach T ∧ ExitSpecification programmedReach F := by
  refine ⟨program_package,RegionCoReachSinkAssemblyNumber,RegionCoReachPointedAssemblyNumber,?_,?_⟩
  · constructor
    · exact region_co_reach_sink_number_empty
    · simpa only [programmed_reach_eq,native_binomial_eq_choose,native_int_prefix_eq_sum] using
        region_co_reach_sink_assembly_number_recurrence
    · simpa only [←sourceSink_eq_native] using source_sink_number_one
    · simpa only [←sourceSink_eq_native] using source_sink_number_two
    · simpa only [←sourceSink_eq_native,native_int_prefix_eq_sum] using source_sink_number_co_reach_sum
    · exact region_co_reach_sink_number_above_size
  · constructor
    · exact region_co_reach_pointed_number_empty
    · simpa only [programmed_reach_eq,native_binomial_eq_choose,native_int_prefix_eq_sum] using
        region_co_reach_pointed_recurrence_full_blocks
    · simpa only [←rootedExit_eq_native] using rooted_exit_number_one
    · simpa only [←rootedExit_eq_native,←strongRoot_eq_native,native_binomial_eq_choose,
        native_int_prefix_eq_sum] using rooted_exit_number_table_formula
    · exact region_co_reach_pointed_number_above_size

#print axioms executable_labeled_package
end ReducibleFlow.Statement
