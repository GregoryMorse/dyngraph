module
public import ConeBlockRecurrence

@[expose] public section

namespace ReducibleFlow.Formal

/-- Executable anchored block table for any supplied block-content
sequence. Its agreement with actual cone counts is proved below. -/
def BlockTable (content : Nat → Nat) : Nat → Nat → Nat
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | n + 1, k + 1 => ((finListing (n + 1)).elements.map (fun i =>
      Binomial n i.val * content (i.val + 1) * BlockTable content (n - i.val) k)).sum
termination_by n _ => n
decreasing_by omega

theorem block_table_recurrence (content : Nat → Nat) (n k : Nat) :
    BlockTable content (n + 1) (k + 1) = ((finListing (n + 1)).elements.map (fun i =>
      Binomial n i.val * content (i.val + 1) * BlockTable content (n - i.val) k)).sum := by
  rw [BlockTable]

theorem block_table_agrees_cones (n k : Nat) :
    BlockTable (fun m => m * ConeNumber m) n k = ConeBlockNumber n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      cases k with
      | zero => rw [BlockTable, cone_block_number_empty]
      | succ k => rw [BlockTable, cone_block_number_empty_positive]
    | succ n =>
      cases k with
      | zero => rw [BlockTable, cone_block_number_nonempty_zero]
      | succ k =>
        rw [block_table_recurrence, cone_block_number_recurrence]
        apply congrArg List.sum
        apply List.map_congr_left
        intro i _
        rw [ih (n - i.val) (by omega) k]
        simp only [Nat.mul_assoc]

end ReducibleFlow.Formal

