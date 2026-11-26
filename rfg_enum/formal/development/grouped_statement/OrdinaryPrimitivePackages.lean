module
public import OrdinaryPrimitiveModels

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem c_ordinary_primitive_exact (period : Nat) (word : List Nat) :
    cOrdinaryPrimitive period word = electionOrdinaryPrimitive period word := by
  unfold cOrdinaryPrimitive electionOrdinaryPrimitive
  by_cases positive : ∀ d ∈ word, 0 < d
  · rw [dite_eq_left positive, dite_eq_left positive]
    dsimp only
    rw [inventory_table_header, cycle_fixed_strong_eq]
    let profile := standaloneUnlabeledWordProfile word positive
    have point : Nat.card (PointedEquivariantRegion (numericCycleProfilePermutation profile)) =
        profile.multiplicity 1 * numericFixedHeaderTable (numericCycleProfileRemoveUnit profile) :=
      (native_card_eq_nat_card _).symm.trans (numeric_pointed_region_table_realization profile)
    rw [point]
    simp only [Int.natCast_mul]
    exact Int.mul_assoc _ _ _
  · rw [dite_eq_right positive, dite_eq_right positive]

#print axioms c_ordinary_primitive_exact
end ReducibleFlow.Statement
