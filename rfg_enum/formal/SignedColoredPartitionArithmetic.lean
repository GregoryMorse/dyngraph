module
public import SignedColoredPartitionBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def signedColoredPartitionTable (ordinary correction : Nat → Int) : Nat → Nat → Nat → Int
  | 0, ku, km => if ku = 0 ∧ km = 0 then 1 else 0
  | n + 1, ku, km => ((List.finRange (n + 1)).map (fun i => (Binomial n i.val : Int) *
      ((if 0 < ku then ordinary (i.val + 1) *
        signedColoredPartitionTable ordinary correction (n - i.val) (ku - 1) km else 0) +
      (if 0 < km then correction (i.val + 1) *
        signedColoredPartitionTable ordinary correction (n - i.val) ku (km - 1) else 0)))).sum
termination_by n => n
decreasing_by all_goals omega

theorem signed_colored_partition_table_exact (ordinary correction : Nat → Int) (n ku km : Nat) :
    signedColoredPartitionTable ordinary correction n ku km =
      SignedColoredPartitionNumber ordinary correction n ku km := by
  induction n using Nat.strongRecOn generalizing ku km with
  | ind n ih =>
    cases n with
    | zero => rw [signedColoredPartitionTable, signed_colored_partition_number_zero]
    | succ n =>
      rw [signedColoredPartitionTable, signed_colored_partition_number_recurrence]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      rw [ih (n - i.val) (by omega) (ku - 1) km,
        ih (n - i.val) (by omega) ku (km - 1)]

theorem signed_colored_partition_table_above_bound (ordinary correction : Nat → Int)
    (n ku km : Nat) (large : n < ku + km) :
    signedColoredPartitionTable ordinary correction n ku km = 0 := by
  rw [signed_colored_partition_table_exact,
    signed_colored_partition_number_above_bound ordinary correction n ku km large]

theorem signed_colored_partition_table_nonempty_no_blocks (ordinary correction : Nat → Int)
    (n : Nat) (positive : 0 < n) : signedColoredPartitionTable ordinary correction n 0 0 = 0 := by
  rw [signed_colored_partition_table_exact,
    signed_colored_partition_number_nonempty_no_blocks ordinary correction n positive]

end ReducibleFlow.Formal

