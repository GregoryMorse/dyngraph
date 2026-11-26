module
public import LabeledTableOperationCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def LabeledTableWithin (bound : Nat) : LabeledTableAddress → Prop
  | .binomial n k => n ≤ bound ∧ k ≤ bound
  | .dyadic exponent => exponent ≤ bound * bound
  | .strong n => n ≤ bound
  | .blocks n k => n ≤ bound ∧ k ≤ bound
  | .acyclic n k => n ≤ bound ∧ k ≤ bound
  | .reachable a n k => a ≤ bound ∧ n ≤ bound ∧ k ≤ bound
  | .marked unmarked marked k => unmarked + marked ≤ bound ∧ k ≤ bound
  | .markedReachable a unmarked marked k => a ≤ bound ∧ unmarked + marked ≤ bound ∧ k ≤ bound
  | .source n => n ≤ bound
  | .rooted n => n ≤ bound

def labeledTableMainBase (bound : Nat) : Nat :=
  bound * bound + 1 + (bound + 1) * (bound + 1)

def labeledTableMainRank (bound mass stage index : Nat) : Nat :=
  labeledTableMainBase bound + (mass * 8 + stage) * (bound + 1) + index

def labeledTableRank (bound : Nat) : LabeledTableAddress → Nat
  | .binomial n k => bound * bound + 1 + n * (bound + 1) + k
  | .dyadic exponent => exponent
  | .strong n => labeledTableMainRank bound n 0 0
  | .blocks n k => labeledTableMainRank bound n 1 k
  | .acyclic n k => labeledTableMainRank bound n 2 k
  | .marked unmarked marked k => labeledTableMainRank bound (unmarked + marked) 3 k
  | .reachable _ n k => labeledTableMainRank bound n 4 k
  | .markedReachable _ unmarked marked k => labeledTableMainRank bound (unmarked + marked) 5 k
  | .source n => labeledTableMainRank bound n 6 0
  | .rooted n => labeledTableMainRank bound n 7 0

theorem bounded_rank_slot_before (step first second index other : Nat)
    (small : index < step) (earlier : first < second) :
    first * step + index < second * step + other := by
  have product := Nat.mul_le_mul_right step (show first + 1 ≤ second by omega)
  rw [Nat.add_mul, Nat.one_mul] at product
  omega

theorem labeled_main_rank_mass_before (bound first firstStage firstIndex second secondStage secondIndex : Nat)
    (stage : firstStage < 8) (index : firstIndex ≤ bound) (mass : first < second) :
    labeledTableMainRank bound first firstStage firstIndex <
      labeledTableMainRank bound second secondStage secondIndex := by
  have slots : first * 8 + firstStage < second * 8 + secondStage := by omega
  have ranked := bounded_rank_slot_before (bound + 1) (first * 8 + firstStage)
    (second * 8 + secondStage) firstIndex secondIndex (by omega) slots
  unfold labeledTableMainRank
  omega

theorem labeled_main_rank_stage_before (bound mass first firstIndex second secondIndex : Nat)
    (index : firstIndex ≤ bound) (stage : first < second) :
    labeledTableMainRank bound mass first firstIndex < labeledTableMainRank bound mass second secondIndex := by
  have ranked := bounded_rank_slot_before (bound + 1) _ _ firstIndex secondIndex (by omega)
    (show mass * 8 + first < mass * 8 + second by omega)
  unfold labeledTableMainRank
  omega

theorem labeled_main_rank_index_before (bound mass stage first second : Nat) (index : first < second) :
    labeledTableMainRank bound mass stage first < labeledTableMainRank bound mass stage second := by
  unfold labeledTableMainRank
  omega

theorem labeled_main_rank_before (bound first firstStage firstIndex second secondStage secondIndex : Nat)
    (stageBound : firstStage < 8) (index : firstIndex ≤ bound)
    (earlier : first < second ∨ (first = second ∧ firstStage < secondStage) ∨
      (first = second ∧ firstStage = secondStage ∧ firstIndex < secondIndex)) :
    labeledTableMainRank bound first firstStage firstIndex <
      labeledTableMainRank bound second secondStage secondIndex := by
  rcases earlier with mass | ⟨same, stage⟩ | ⟨same, sameStage, indexEarlier⟩
  · exact labeled_main_rank_mass_before _ _ _ _ _ _ _ stageBound index mass
  · subst second
    exact labeled_main_rank_stage_before _ _ _ _ _ _ index stage
  · subst second
    subst secondStage
    exact labeled_main_rank_index_before _ _ _ _ _ indexEarlier

theorem labeled_binomial_rank_before_main (bound n k mass stage index : Nat)
    (nBound : n ≤ bound) (kBound : k ≤ bound) :
    labeledTableRank bound (.binomial n k) < labeledTableMainRank bound mass stage index := by
  have ranked := bounded_rank_slot_before (bound + 1) n (bound + 1) k 0 (by omega) (by omega)
  simp only [labeledTableRank, labeledTableMainRank, labeledTableMainBase]
  omega

theorem labeled_dyadic_rank_before_main (bound exponent mass stage index : Nat)
    (exponentBound : exponent ≤ bound * bound) :
    labeledTableRank bound (.dyadic exponent) < labeledTableMainRank bound mass stage index := by
  simp only [labeledTableRank, labeledTableMainRank, labeledTableMainBase]
  omega

end ReducibleFlow.Formal

