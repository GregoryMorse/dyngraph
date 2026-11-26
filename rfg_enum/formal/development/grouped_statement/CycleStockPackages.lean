module
public import CycleStockProducer
public import CycleStockSpecificationModels
public import CardinalCyclePackages

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

/-- The full eight-equation predicates agree for every finite stock tuple,
not just the tuple returned by the producer. -/
theorem stock_equations_iff (bound : Nat) (o : CycleStockOperands) :
    CycleStockEquations bound o ↔ CycleFunctionalEquations bound (stockFunctionalOperands o) := by
  have equal (first second : CycleStock) : first=second ↔ stockObserve first=stockObserve second :=
    ⟨fun same => congrArg stockObserve same,fun same => stock_observe_injective same⟩
  unfold CycleStockEquations CycleFunctionalEquations stockFunctionalOperands
  simp_rw [equal]
  simp only [stock_observe_set,stock_observe_mul,stock_observe_add_list,List.map_cons,List.map_nil,
    stock_observe_scale,stock_observe_one,stock_observe_x,stock_observe_compose]

theorem stock_rooted_coefficient_native (bound : Nat) (profile : NumericCycleProfile) :
    stockRootedCoefficient bound profile=cRootedCoefficient bound profile := by
  have same := congrArg (fun o : CycleFunctionalOperands => o.rooted
    (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)) (stock_operands_bridge bound)
  change stockObserve (stockOperands bound).rooted
    (fun word => if word=unrestrictedCycleProfileWord profile then 1 else 0)=_ at same
  rw [stock_observe_coefficient] at same
  exact same

/-- The complete cardinal-cycle contract is retained in both directions. -/
theorem stock_cardinal_cycle_iff : StockCardinalCycleSpecification ↔ CardinalCycleSpecification := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro bound
      have equations := (stock_equations_iff bound (stockOperands bound)).mp (h.equations bound)
      simpa only [stock_operands_bridge] using equations
    · simpa only [stock_rooted_coefficient_native] using h.normalization
  · intro h
    refine ⟨?_, ?_⟩
    · intro bound
      apply (stock_equations_iff bound (stockOperands bound)).mpr
      rw [stock_operands_bridge]
      exact h.equations bound
    · simpa only [stock_rooted_coefficient_native] using h.normalization

theorem stock_cardinal_cycle_package : StockCardinalCycleSpecification :=
  stock_cardinal_cycle_iff.mpr cardinal_cycle_package

/-- The original eight equations do not mention the stored product. This
must not be mistaken for uniqueness of the entire nine-field record. -/
theorem stock_equations_product_irrelevance (bound : Nat) (o : CycleStockOperands) (product : CycleStock) :
    CycleStockEquations bound {o with product := product} ↔ CycleStockEquations bound o := Iff.rfl

/-- The actual closed producer also fixes its intermediate product. -/
theorem stock_product_evaluation (bound : Nat) :
    (stockOperands bound).product=stockMul bound
      (stockMul bound (stockOperands bound).marked (stockOperands bound).child) (stockOperands bound).forest := rfl

/-- A concrete guard against claiming that the eight equations alone
uniquely characterize all nine stored operands. -/
theorem stock_eight_equations_not_unique (bound : Nat) :
    ∃ first second : CycleStockOperands, first≠second ∧
      CycleStockEquations bound first ∧ CycleStockEquations bound second := by
  let first := {stockOperands bound with product := (0 : CycleStock)}
  let second := {stockOperands bound with product := stockAtom [] 1}
  refine ⟨first,second,?_,?_,?_⟩
  · intro same
    have coefficient := congrArg (fun o : CycleStockOperands => o.product []) same
    change (0 : Rat)=(stockAtom [] 1) [] at coefficient
    simpa [stockAtom] using coefficient
  · exact (stock_equations_product_irrelevance bound (stockOperands bound) 0).mpr
      (stock_cardinal_cycle_package.equations bound)
  · exact (stock_equations_product_irrelevance bound (stockOperands bound) (stockAtom [] 1)).mpr
      (stock_cardinal_cycle_package.equations bound)

end ReducibleFlow.Statement
