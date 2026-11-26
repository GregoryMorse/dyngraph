module
public import CycleStockTreeContraction

/-! Finite iteration characterizations and the concrete marked producer.
All boundedness and contraction conditions are discharged for that producer. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem stock_window_cut_self (bound : Nat) (stock : CycleStock) :
    stockWindow (bound+1) (stockCut bound stock)=stockCut bound stock := by
  simpa [stockWindow] using stock_window_idempotent (bound+1) stock

theorem stock_scale_degree_bound (bound : Nat) (scalar : Rat) (stock : CycleStock) :
    StockDegreeBound bound (stockScale bound scalar stock) := by
  have window : stockWindow (bound+1) (stockScale bound scalar stock)=stockScale bound scalar stock := by
    unfold stockScale
    rw [stock_window_raw_scale,stock_window_cut_self]
  have bounded := stock_window_bound bound (stockScale bound scalar stock)
  rwa [window] at bounded

theorem stock_add_degree_bound (bound : Nat) (stocks : List CycleStock) :
    StockDegreeBound bound (stockAdd bound stocks) := by
  have window : stockWindow (bound+1) (stockAdd bound stocks)=stockAdd bound stocks := by
    simp only [stockAdd,stock_window_list_sum,List.map_map,Function.comp_def,stock_window_cut_self]
  have bounded := stock_window_bound bound (stockAdd bound stocks)
  rwa [window] at bounded

theorem stock_iterate_picard (step : CycleStock → CycleStock) (fuel : Nat) :
    stockIterate step fuel=finitePicard step 0 fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change step (stockIterate step fuel)=step (finitePicard step 0 fuel)
    rw [ih]

/-- Supporting finite-filtration law. It supplies no operator: each
application below proves the actual step's boundedness and contraction. -/
theorem stock_contractive_fixed (bound : Nat) (step : CycleStock → CycleStock)
    (bounded : ∀ stock, StockDegreeBound bound (step stock))
    (contract : ∀ depth first second, StockAgreement depth first second →
      StockAgreement (depth+1) (step first) (step second)) :
    step (stockIterate step (bound+1))=stockIterate step (bound+1) := by
  have agree := finite_picard_agreement StockAgreement step (by intro first second; rfl)
    contract (bound+1) 0 (step 0)
  rw [finite_picard_shift] at agree
  have outputBound : StockDegreeBound bound (finitePicard step 0 (bound+1)) := bounded _
  have equal := stock_window_separated bound _ _ outputBound (bounded _) agree
  simpa only [stock_iterate_picard] using equal.symm

theorem stock_contractive_unique (bound : Nat) (step : CycleStock → CycleStock)
    (bounded : ∀ stock, StockDegreeBound bound (step stock))
    (contract : ∀ depth first second, StockAgreement depth first second →
      StockAgreement (depth+1) (step first) (step second))
    (candidate : CycleStock) (fixed : step candidate=candidate) :
    candidate=stockIterate step (bound+1) := by
  have stable : ∀ fuel, finitePicard step candidate fuel=candidate := by
    intro fuel
    induction fuel with
    | zero => rfl
    | succ fuel ih =>
      change step (finitePicard step candidate fuel)=candidate
      rw [ih,fixed]
  have agree := finite_picard_agreement StockAgreement step (by intro first second; rfl)
    contract (bound+1) candidate 0
  rw [stable] at agree
  have candidateBound : StockDegreeBound bound candidate := by rw [←fixed]; exact bounded _
  have outputBound : StockDegreeBound bound (finitePicard step 0 (bound+1)) := bounded _
  simpa only [stock_iterate_picard] using
    stock_window_separated bound _ _ candidateBound outputBound agree

theorem stock_tree_unique_fixed (bound : Nat) (candidate : CycleStock)
    (fixed : stockTreeStep bound candidate=candidate) :
    candidate=stockIterate (stockTreeStep bound) (bound+1) :=
  stock_contractive_unique bound (stockTreeStep bound) (stock_tree_step_bounded bound)
    (fun depth first second agree => stock_tree_step_contraction depth bound first second agree) candidate fixed

def stockMarkedStep (bound : Nat) (cone child forest marked : CycleStock) : CycleStock :=
  stockAdd bound [cone,stockScale bound 2
    (stockMul bound (stockMul bound (stockMul bound (stockAtom [1] 1) marked) child) forest)]

theorem stock_marked_step_bounded (bound : Nat) (cone child forest marked : CycleStock) :
    StockDegreeBound bound (stockMarkedStep bound cone child forest marked) :=
  stock_add_degree_bound bound _

theorem stock_marked_step_contraction (depth bound : Nat) (cone child forest first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement (depth+1) (stockMarkedStep bound cone child forest first)
      (stockMarkedStep bound cone child forest second) := by
  have x := stock_x_mul_contraction depth bound first second agree
  have inner := stock_mul_causal (depth+1) bound _ _ child child x rfl
  have outer := stock_mul_causal (depth+1) bound _ _ forest forest inner rfl
  have term := stock_scale_causal (depth+1) bound 2 _ _ outer
  unfold stockMarkedStep
  apply stock_add_causal
  unfold StockAgreement at term
  simp only [List.map_cons,List.map_nil,term]

theorem stock_marked_fixed (bound : Nat) (cone child forest : CycleStock) :
    stockMarkedStep bound cone child forest
      (stockIterate (stockMarkedStep bound cone child forest) (bound+1))=
      stockIterate (stockMarkedStep bound cone child forest) (bound+1) :=
  stock_contractive_fixed bound (stockMarkedStep bound cone child forest)
    (stock_marked_step_bounded bound cone child forest)
    (fun depth first second agree => stock_marked_step_contraction depth bound cone child forest first second agree)

theorem stock_marked_unique (bound : Nat) (cone child forest candidate : CycleStock)
    (fixed : stockMarkedStep bound cone child forest candidate=candidate) :
    candidate=stockIterate (stockMarkedStep bound cone child forest) (bound+1) :=
  stock_contractive_unique bound (stockMarkedStep bound cone child forest)
    (stock_marked_step_bounded bound cone child forest)
    (fun depth first second agree => stock_marked_step_contraction depth bound cone child forest first second agree)
    candidate fixed

end ReducibleFlow.Statement
