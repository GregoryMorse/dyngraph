module
public import LabeledTableBitComplexity

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

def EventuallyCostDominated (cost upper : Nat → Nat) : Prop :=
  ∃ constant cutoff, ∀ size, cutoff ≤ size → cost size ≤ constant * upper size

def RegularMultiplicationCost (multiplication : Nat → Nat) (growth : Nat) : Prop :=
  (∀ bits, 0 < bits → bits ≤ multiplication bits) ∧
  (∀ first second, first ≤ second → multiplication first ≤ multiplication second) ∧
  (∀ bits, 0 < bits → multiplication (248 * bits) ≤ growth * multiplication bits)

theorem labeled_operand_bits_positive (bound : Nat) : 0 < labeledTableOperandBits bound := by
  unfold labeledTableOperandBits
  omega

theorem labeled_table_bit_complexity (multiplication : Nat → Nat) (growth : Nat)
    (regular : RegularMultiplicationCost multiplication growth) :
    EventuallyCostDominated
      (fun bound => labeledTableBitWork (fixedWordBitCostModel multiplication (labeledTableOperandBits bound)) bound)
      (fun bound => bound ^ 7 * multiplication (bound * bound)) := by
  refine ⟨225280 * growth, 1, ?_⟩
  intro bound positive
  exact labeled_table_bit_complexity_bound multiplication growth bound (by omega)
    (regular.1 _ (labeled_operand_bits_positive bound)) regular.2.1 regular.2.2

theorem labeled_table_full_resource_theorem (multiplication : Nat → Nat) (growth bound : Nat)
    (positive : 0 < bound) (regular : RegularMultiplicationCost multiplication growth) :
    (∀ address, LabeledTableWithin bound address → labeledTableCache bound address = labeledTableValue address) ∧
    labeledTableArithmeticWork bound ≤ 100 * (bound + 1) ^ 7 ∧
    (∀ value, value ∈ labeledTableIntermediates bound → IntegerFitsSignedBits value (labeledTableOperandBits bound)) ∧
    labeledTableOperandBits bound ≤ 62 * (bound + 1) ^ 2 ∧
    labeledTableBitWork (fixedWordBitCostModel multiplication (labeledTableOperandBits bound)) bound ≤
      (225280 * growth) * (bound ^ 7 * multiplication (bound * bound)) := by
  exact ⟨labeled_table_cache_exact bound positive, labeled_table_arithmetic_work_bound bound,
    labeled_cached_operand_bit_bound bound positive, labeled_table_operand_bits_quadratic bound,
    labeled_table_bit_complexity_bound multiplication growth bound positive
      (regular.1 _ (labeled_operand_bits_positive bound)) regular.2.1 regular.2.2⟩

theorem schoolbook_multiplication_cost_regular :
    RegularMultiplicationCost (fun bits => bits * bits) 61504 := by
  refine ⟨?_, ?_, ?_⟩
  · intro bits positive
    have bound := Nat.mul_le_mul_left bits (show 1 ≤ bits by omega)
    simpa only [Nat.mul_one] using bound
  · intro first second bound
    exact Nat.mul_le_mul bound bound
  · intro bits _
    have identity : (248 * bits) * (248 * bits) = 61504 * (bits * bits) := by
      change (248 * bits) * (248 * bits) = (248 * 248) * (bits * bits)
      ac_rfl
    exact Nat.le_of_eq identity

theorem labeled_table_schoolbook_bit_complexity :
    EventuallyCostDominated
      (fun bound => labeledTableBitWork (fixedWordBitCostModel (fun bits => bits * bits) (labeledTableOperandBits bound)) bound)
      (fun bound => bound ^ 11) := by
  obtain ⟨constant, cutoff, bound⟩ := labeled_table_bit_complexity
    (fun bits => bits * bits) 61504 schoolbook_multiplication_cost_regular
  refine ⟨constant, cutoff, ?_⟩
  intro size large
  have work := bound size large
  dsimp only at work ⊢
  have identity : size ^ 7 * ((size * size) * (size * size)) = size ^ 11 := by
    rw [show size * size = size ^ 2 by simp [Nat.pow_succ], ← Nat.pow_add, ← Nat.pow_add]
  rw [identity] at work
  exact work

end ReducibleFlow.Formal

