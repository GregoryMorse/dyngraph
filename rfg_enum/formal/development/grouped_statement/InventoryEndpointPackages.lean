module
public import InventoryEndpointModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

theorem partition_nat_sum_eq (bound : Nat) (weight : NumericCycleProfile → Nat) :
    partitionNatSum bound weight = ((arithmeticNumericInventoryProfiles bound).map weight).sum := by
  unfold partitionNatSum arithmeticNumericInventoryProfiles
  simp only [cycle_partition_sum_eq, List.map_flatMap, List.map_map, Function.comp_def]
  generalize List.range (bound+1) = sizes
  induction sizes with
  | nil => rfl
  | cons size sizes ih =>
    simpa only [List.map_cons, List.flatMap_cons, List.sum_cons, List.sum_append] using
      congrArg (fun total => ((arithmeticPartitionVectors size size).map
        (fun vector => weight (arithmeticPartitionNumericProfile size vector))).sum + total) ih

theorem inventory_co_update_eq (pointed : Bool)
    (previous reachable : NumericCycleProfile → NumericCycleProfile → NumericCycleProfile → Nat)
    (a p o : NumericCycleProfile) : inventoryCoUpdate pointed previous reachable a p o =
      (if pointed then pointedCoreachProfileTransitionCell previous reachable a p o
       else coreachSinkProfileTransitionCell previous reachable a p o) := by
  cases pointed <;> unfold inventoryCoUpdate inventoryExitPort
  · simp only [Bool.false_eq_true, ite_false, cycle_split_eq, inventory_convolution_eq]
    rfl
  · simp only [ite_true, cycle_split_eq, inventory_convolution_eq]
    rfl

theorem inventory_co_run_eq (pointed : Bool) (fuel : Nat) :
    inventoryCoRun pointed fuel = coRun pointed fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change inventoryCoUpdate pointed (inventoryCoRun pointed fuel)
      (fun a p o => (inventoryTable (.reachable a p o)).toNat) = coTransition pointed (coRun pointed fuel)
    rw [ih, inventory_table_eq]
    funext a p o
    exact inventory_co_update_eq pointed _ _ a p o

theorem inventory_co_eq (pointed : Bool) (a p o : NumericCycleProfile) :
    inventoryCo pointed a p o = compiledCo pointed a p o :=
  congrFun (congrFun (congrFun (inventory_co_run_eq pointed (cycleMass p+1)) a) p) o

theorem inventory_co_sum_eq (pointed : Bool) (a p : NumericCycleProfile) :
    inventoryCoSum pointed a p = compiledCoSum pointed a p := by
  have callbacks : inventoryCo pointed a p = compiledCo pointed a p :=
    funext (fun o => inventory_co_eq pointed a p o)
  simp only [inventoryCoSum, compiledCoSum, partition_nat_sum_eq,
    inventoryExitPort, callbacks]

theorem inventory_endpoint_fixed_eq (pointed loops : Bool) (p : NumericCycleProfile) :
    inventoryEndpointFixed pointed loops p = compiledEndpointFixed pointed loops p := by
  simp only [inventoryEndpointFixed, compiledEndpointFixed, cycle_split_eq,
    inventory_table_eq, inventory_co_sum_eq]

theorem inventory_endpoint_numerator_eq (pointed loops : Bool) (n : Nat) :
    inventoryEndpointNumerator pointed loops n = compiledEndpointNumerator pointed loops n := by
  simp only [inventoryEndpointNumerator, compiledEndpointNumerator, cycle_partition_sum_eq,
    inventory_endpoint_fixed_eq]

/-- Both distinct marked endpoint families and both loop policies, with exact integrality. -/
theorem inventory_endpoint_numerator_exact (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : inventoryEndpointNumerator pointed loops (n-2) =
      endpointOrbitCount pointed loops n h t * (n-2).factorial := by
  rw [inventory_endpoint_numerator_eq]
  exact compiled_endpoint_numerator_exact pointed loops n h t different

theorem inventory_endpoint_orbit_count (pointed loops : Bool) (n : Nat) (h t : Fin n)
    (different : t≠h) : endpointOrbitCount pointed loops n h t =
      inventoryEndpointNumerator pointed loops (n-2)/(n-2).factorial := by
  rw [inventory_endpoint_numerator_eq]
  exact compiled_endpoint_orbit_count pointed loops n h t different

#print axioms inventory_endpoint_numerator_exact
#print axioms inventory_endpoint_orbit_count
end ReducibleFlow.Statement
