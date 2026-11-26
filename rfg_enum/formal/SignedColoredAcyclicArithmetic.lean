module
public import SignedColoredSourceRecurrence

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem signed_colored_acyclic_inventory_number_zero (ordinary correction : Nat → Int) (ku km : Nat) :
    SignedColoredAcyclicInventoryNumber ordinary correction 0 ku km = if ku = 0 ∧ km = 0 then 1 else 0 :=
  signed_colored_acyclic_inventory_empty (finListing 0) (fun v => Fin.elim0 v) ordinary correction ku km

theorem signed_colored_acyclic_inventory_number_above_bound (ordinary correction : Nat → Int)
    (n ku km : Nat) (large : n < ku + km) :
    SignedColoredAcyclicInventoryNumber ordinary correction n ku km = 0 :=
  signed_colored_acyclic_inventory_above_bound (finListing n) ordinary correction ku km
    ((fin_listing_length n).symm ▸ large)

theorem signed_colored_acyclic_inventory_number_nonempty_no_blocks (ordinary correction : Nat → Int)
    (n : Nat) (positive : 0 < n) : SignedColoredAcyclicInventoryNumber ordinary correction n 0 0 = 0 :=
  signed_colored_acyclic_inventory_nonempty_no_blocks (finListing n) ordinary correction ⟨0, positive⟩

def signedColoredAcyclicInventoryTable (ordinary correction : Nat → Int) : Nat → Nat → Nat → Int
  | 0, ku, km => if ku = 0 ∧ km = 0 then 1 else 0
  | n + 1, ku, km => if n + 1 < ku + km then 0 else
      IntPrefixSum (ku + 1) (fun a => IntPrefixSum (km + 1) (fun b =>
        ((List.finRange (n + 1)).map (fun i =>
          nonemptySourceSign (a + b) * (Binomial (n + 1) (i.val + 1) : Int) *
            signedColoredPartitionTable ordinary correction (i.val + 1) a b *
              (2 ^ ((i.val + 1) * (ku - a)) : Nat) *
                signedColoredAcyclicInventoryTable ordinary correction (n - i.val) (ku - a) (km - b))).sum))
termination_by n => n
decreasing_by all_goals omega

theorem signed_colored_acyclic_inventory_table_exact (ordinary correction : Nat → Int) (n ku km : Nat) :
    signedColoredAcyclicInventoryTable ordinary correction n ku km =
      SignedColoredAcyclicInventoryNumber ordinary correction n ku km := by
  induction n using Nat.strongRecOn generalizing ku km with
  | ind n ih =>
    cases n with
    | zero => rw [signedColoredAcyclicInventoryTable, signed_colored_acyclic_inventory_number_zero]
    | succ n =>
      rw [signedColoredAcyclicInventoryTable]
      by_cases large : n + 1 < ku + km
      · rw [if_pos large, signed_colored_acyclic_inventory_number_above_bound ordinary correction (n + 1) ku km large]
      · rw [if_neg large, signed_colored_acyclic_inventory_number_recurrence ordinary correction n ku km (by omega) (by omega)]
        apply int_prefix_sum_congr
        intro a _
        apply int_prefix_sum_congr
        intro b _
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        rw [signed_colored_partition_table_exact, ih (n - i.val) (by omega) (ku - a) (km - b)]

theorem signed_colored_acyclic_inventory_table_above_bound (ordinary correction : Nat → Int)
    (n ku km : Nat) (large : n < ku + km) :
    signedColoredAcyclicInventoryTable ordinary correction n ku km = 0 := by
  rw [signed_colored_acyclic_inventory_table_exact,
    signed_colored_acyclic_inventory_number_above_bound ordinary correction n ku km large]

theorem signed_colored_acyclic_inventory_table_nonempty_no_blocks (ordinary correction : Nat → Int)
    (n : Nat) (positive : 0 < n) : signedColoredAcyclicInventoryTable ordinary correction n 0 0 = 0 := by
  rw [signed_colored_acyclic_inventory_table_exact,
    signed_colored_acyclic_inventory_number_nonempty_no_blocks ordinary correction n positive]

end ReducibleFlow.Formal

