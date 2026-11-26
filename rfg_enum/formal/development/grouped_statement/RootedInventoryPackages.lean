module
public import RootedInventoryModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
attribute [local instance] cycle_partition_finite

theorem census_rank_exact address : censusRank address=cycleRank address := by
  cases address <;> rfl

theorem census_table_exact : censusTable=inventoryTable := by
  funext address
  unfold censusTable inventoryTable
  rw [census_rank_exact]

theorem census_reach_exact a p : censusReach a p=compiledCycleReach a p := by
  simp only [censusReach,compiledCycleReach,partition_inventory_sum_eq,census_table_exact,inventory_table_eq]

theorem census_rooted_exact p : censusRooted p=compiledCycleRooted p := by
  simp only [censusRooted,compiledCycleRooted,cycle_split_eq,census_reach_exact,census_table_exact,inventory_table_eq]
  simp only [mul_assoc]

theorem census_fixed_exact kind p : censusFixed kind p=compiledCycleFixed kind p := by
  cases kind <;> simp only [censusFixed,compiledCycleFixed,census_rooted_exact,census_reach_exact,census_table_exact,inventory_table_eq]

/-- Natural-valued version of the existing exact partition reindexing. -/
theorem partition_population_nat (n : Nat) (value : NumericCycleProfile → Nat) :
    populationSum (fun parts : CyclePartition n => value (cyclePartitionNumericProfile n parts))=
      ((arithmeticPartitionVectors n n).map (fun vector => value (arithmeticPartitionNumericProfile n vector))).sum := by
  rw [listing_sum (oeisArithmeticCyclePartitionListing n)]
  unfold oeisArithmeticCyclePartitionListing
  simp only [List.map_map,Function.comp_def]
  change (((arithmeticPartitionVectors n n).attach.map
    (fun vector => value (arithmeticPartitionNumericProfile n vector.val))).sum)=_
  rw [← List.attach_map_val (l := arithmeticPartitionVectors n n)]

theorem census_numerator_exact kind n : censusNumerator kind n=compiledCycleNumerator kind n := by
  unfold censusNumerator compiledCycleNumerator
  rw [partition_population_nat n (fun profile => arithmeticCycleClassWeight profile * censusFixed kind profile)]
  simp only [census_fixed_exact]

theorem census_reach_nat_exact a p o : censusReachNat a p o=compiledReachNat a p o := by
  simp only [censusReachNat,compiledReachNat,census_table_exact,inventory_table_eq]

theorem census_co_step_exact pointed previous a p output :
    censusCoStep pointed previous a p output=coTransition pointed previous a p output := by
  cases pointed <;>
    simp only [censusCoStep,coTransition,Bool.false_eq_true,ite_false,ite_true,census_reach_nat_exact,
      cycle_split_eq,inventory_convolution_eq,inventoryMatch,
      coreachSinkProfileTransitionCell,pointedCoreachProfileTransitionCell,
      guardedCoreachedInventoryConvolutionCell,guardedPointedCoreachedInventoryConvolutionCell,
      coreachedInventoryConvolutionCell,pointedCoreachedInventoryConvolutionCell,
      coreachedInventoryCoefficientCell]
  all_goals congr 2; apply congrArg List.sum; apply List.map_congr_left; intro selected present
  all_goals by_cases empty : numericCycleProfileWeight (numericCycleRemainderProfile p selected)=0 <;> simp [empty]

theorem census_co_run_exact pointed fuel : censusCoRun pointed fuel=coRun pointed fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change censusCoStep pointed (censusCoRun pointed fuel)=coTransition pointed (coRun pointed fuel)
    rw [ih]
    funext a p output
    exact census_co_step_exact pointed _ a p output

theorem census_co_exact pointed a p o : censusCo pointed a p o=compiledCo pointed a p o := by
  simp only [censusCo,compiledCo,census_co_run_exact]

theorem census_co_sum_exact pointed a p : censusCoSum pointed a p=compiledCoSum pointed a p := by
  unfold censusCoSum compiledCoSum
  rw [partition_inventory_sum_eq]
  simp only [census_co_exact]
  unfold arithmeticProfileInventorySum
  generalize arithmeticNumericInventoryProfiles (cycleMass (if pointed then numericRootPoolProfile p else p)) = profiles
  have castSum : (profiles.map (fun output => (compiledCo pointed a p output : Int))).sum=
      ((profiles.map (compiledCo pointed a p)).sum : Int) := by
    induction profiles with
    | nil => rfl
    | cons first rest ih => simp only [List.map_cons,List.sum_cons,Int.natCast_add,ih]
  rw [castSum,Int.toNat_natCast]

theorem census_endpoint_fixed_exact pointed loops p :
    censusEndpointFixed pointed loops p=compiledEndpointFixed pointed loops p := by
  simp only [censusEndpointFixed,compiledEndpointFixed,cycle_split_eq,
    census_co_sum_exact,census_table_exact,inventory_table_eq]

theorem census_endpoint_numerator_exact pointed loops n :
    censusEndpointNumerator pointed loops n=compiledEndpointNumerator pointed loops n := by
  unfold censusEndpointNumerator compiledEndpointNumerator
  rw [partition_population_nat n (fun profile => arithmeticCycleClassWeight profile * censusEndpointFixed pointed loops profile)]
  simp only [census_endpoint_fixed_exact]

theorem rooted_inventory_package : RootedInventorySpecification := by
  constructor
  · simpa only [census_table_exact] using inventory_table_fixed
  · simpa only [census_table_exact] using inventory_table_unique
  · simpa only [census_table_exact] using inventory_table_header
  · intro kind n h
    rw [census_numerator_exact]
    exact compiled_cycle_orbit_count kind n h
  · intro kind n
    rw [census_numerator_exact]
    exact compiled_cycle_numerator_divisible kind n
  · intro pointed loops n h t different
    rw [census_endpoint_numerator_exact]
    exact compiled_endpoint_numerator_exact pointed loops n h t different
  · intro pointed loops n h t different
    rw [census_endpoint_numerator_exact]
    exact compiled_endpoint_orbit_count pointed loops n h t different

end ReducibleFlow.Statement
