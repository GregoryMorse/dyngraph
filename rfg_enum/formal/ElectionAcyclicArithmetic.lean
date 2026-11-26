module
public import SignedColoredAcyclicArithmetic
public import ElectionAcyclicInventoryCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

noncomputable def electionAcyclicTable (mode : ElectionMode) (n ku km : Nat) : Int :=
  signedColoredAcyclicInventoryTable electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km

theorem election_acyclic_table_exact (mode : ElectionMode) (n ku km : Nat) :
    electionAcyclicTable mode n ku km = ElectionAcyclicInventoryNumber mode n ku km :=
  signed_colored_acyclic_inventory_table_exact electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km

theorem actual_election_acyclic_table_sum (mode : ElectionMode) (n : Nat) :
    (ElectionGraphNumber mode n : Int) =
      IntPrefixSum (n + 1) (fun ku => IntPrefixSum (n + 1) (fun km => electionAcyclicTable mode n ku km)) := by
  rw [actual_election_acyclic_inventory_numeric_sum]
  apply int_prefix_sum_congr
  intro ku _
  apply int_prefix_sum_congr
  intro km _
  exact (election_acyclic_table_exact mode n ku km).symm

theorem election_acyclic_table_empty (mode : ElectionMode) (ku km : Nat) :
    electionAcyclicTable mode 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0 := by
  rw [election_acyclic_table_exact, election_acyclic_inventory_empty]

theorem election_acyclic_table_above_bound (mode : ElectionMode) (n ku km : Nat) (large : n < ku + km) :
    electionAcyclicTable mode n ku km = 0 :=
  signed_colored_acyclic_inventory_table_above_bound electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n ku km large

theorem election_acyclic_table_nonempty_no_blocks (mode : ElectionMode) (n : Nat) (positive : 0 < n) :
    electionAcyclicTable mode n 0 0 = 0 :=
  signed_colored_acyclic_inventory_table_nonempty_no_blocks electionUnmarkedBlockKernel (electionMarkedBlockKernel mode) n positive

end ReducibleFlow.Formal

