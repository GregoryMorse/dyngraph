module
public import NumericWeakCompositions
public import ExponentialFactorials

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {I : Type u}

/-- The binomial-product loop used by the production _ffdp_multinom. -/
def numericSequentialMultinomial : Nat → List Nat → Nat
  | _, [] => 1
  | total, first :: rest =>
      Binomial total first * numericSequentialMultinomial (total - first) rest

theorem numeric_sequential_multinomial_empty (total : Nat) :
    numericSequentialMultinomial total [] = 1 := rfl

theorem numeric_factorial_product_positive (parts : List Nat) :
    0 < (parts.map Factorial).prod := by
  induction parts with
  | nil => decide
  | cons first rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_pos (factorial_positive first) ih

/-- Exact scaling identity, including all zero components. -/
theorem numeric_sequential_multinomial_scaled (total : Nat) (parts : List Nat)
    (sum : parts.sum = total) :
    numericSequentialMultinomial total parts * (parts.map Factorial).prod = Factorial total := by
  induction parts generalizing total with
  | nil =>
    have zero : total = 0 := by simpa using sum.symm
    subst total
    rfl
  | cons first rest ih =>
    have bounded : first ≤ total := by simp only [List.sum_cons] at sum; omega
    have remaining : rest.sum = total - first := by simp only [List.sum_cons] at sum; omega
    have tail := ih (total - first) remaining
    simp only [numericSequentialMultinomial, List.map_cons, List.prod_cons]
    calc
      (Binomial total first * numericSequentialMultinomial (total - first) rest) *
          (Factorial first * (rest.map Factorial).prod) =
        Binomial total first * Factorial first *
          (numericSequentialMultinomial (total - first) rest * (rest.map Factorial).prod) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = Binomial total first * Factorial first * Factorial (total - first) := by rw [tail]
      _ = Factorial total := binomial_factorial_identity total first bounded

theorem numeric_sequential_multinomial_quotient (total : Nat) (parts : List Nat)
    (sum : parts.sum = total) :
    numericSequentialMultinomial total parts =
      Factorial total / (parts.map Factorial).prod := by
  rw [← numeric_sequential_multinomial_scaled total parts sum]
  exact (Nat.mul_div_cancel _ (numeric_factorial_product_positive parts)).symm

theorem numeric_multinomial_factorial_divides (total : Nat) (parts : List Nat)
    (sum : parts.sum = total) :
    (parts.map Factorial).prod ∣ Factorial total :=
  ⟨numericSequentialMultinomial total parts,
    ((Nat.mul_comm _ _).trans (numeric_sequential_multinomial_scaled total parts sum)).symm⟩

theorem numeric_composition_sequential_weight (arity total : Nat) (parts : List Nat)
    (member : parts ∈ numericWeakCompositions arity total) :
    numericSequentialMultinomial total parts =
      Factorial total / (parts.map Factorial).prod :=
  numeric_sequential_multinomial_quotient total parts ((numeric_weak_compositions_mem arity total parts).mp member).2

/-- A guarded binomial loop is the same numerical row weight as the
arithmetic factorial quotient, for all candidate populations. -/
def numericPopulationSequentialCoefficient (total : Nat) (classes : List I) (counts : I → Nat) : Nat :=
  if (classes.map counts).sum = total then numericSequentialMultinomial total (classes.map counts) else 0

theorem numeric_population_sequential_coefficient_exact (total : Nat)
    (classes : List I) (counts : I → Nat) :
    numericPopulationSequentialCoefficient total classes counts =
      numericColorPopulationCoefficient total classes counts := by
  unfold numericPopulationSequentialCoefficient numericColorPopulationCoefficient
  by_cases sum : (classes.map counts).sum = total
  · rw [if_pos sum, if_pos sum, numeric_sequential_multinomial_quotient total (classes.map counts) sum,
      List.map_map]
    rfl
  · rw [if_neg sum, if_neg sum]

end ReducibleFlow.Formal

