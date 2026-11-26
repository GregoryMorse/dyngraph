module
public import CycleStockRegularity

/-! Composition causality uses the proved positive-letter invariant.
It is not asserted for arbitrary stocks containing period-zero letters. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem stock_window_sum {A : Type} (depth : Nat) (input : A →₀ Rat)
    (term : A → Rat → CycleStock) :
    stockWindow depth (input.sum term)=input.sum (fun a coefficient => stockWindow depth (term a coefficient)) :=
  map_sum (stockWindowHom depth) _ _

theorem stock_prefix_fold_causal (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) (word : List Nat) (good : ¬0∈word)
    (initial₁ initial₂ : CycleStock) (initialAgree : StockAgreement depth initial₁ initial₂) :
    StockAgreement depth
      (word.foldl (fun previous period => stockMul bound previous (stockAdams bound period first)) initial₁)
      (word.foldl (fun previous period => stockMul bound previous (stockAdams bound period second)) initial₂) := by
  induction word generalizing initial₁ initial₂ with
  | nil => exact initialAgree
  | cons period tail ih =>
    have positive : 0<period := by
      have nonzero : period≠0 := by intro zero; subst period; exact good (by simp)
      omega
    have tailGood : ¬0∈tail := by intro bad; exact good (by simp [bad])
    exact ih tailGood _ _ (stock_mul_causal depth bound _ _ _ _ initialAgree
      (stock_adams_causal depth bound period positive first second agree))

theorem stock_prefix_causal (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) (word : List Nat) (good : ¬0∈word) :
    StockAgreement depth (stockPrefix bound first word) (stockPrefix bound second word) :=
  stock_prefix_fold_causal depth bound first second agree word good _ _ rfl

theorem stock_compose_causal (depth bound : Nat) (outer first second : CycleStock)
    (regular : StockRegular outer) (agree : StockAgreement depth first second) :
    StockAgreement depth (stockCompose bound outer first) (stockCompose bound outer second) := by
  unfold StockAgreement stockCompose
  rw [stock_window_sum,stock_window_sum]
  apply Finset.sum_congr rfl
  intro word member
  dsimp only
  rw [stock_window_raw_scale,stock_window_raw_scale]
  exact congrArg (stockRawScale (outer word))
    (stock_prefix_causal depth bound first second agree word (stock_regular_support outer regular word member))

def stockBlockStep (bound : Nat) (outer block : CycleStock) : CycleStock :=
  stockMul bound (stockAtom [1] 1) (stockCompose bound outer block)

theorem stock_block_step_bounded (bound : Nat) (outer block : CycleStock) :
    StockDegreeBound bound (stockBlockStep bound outer block) :=
  stock_mul_degree_bound bound _ _

theorem stock_block_step_contraction (depth bound : Nat) (outer first second : CycleStock)
    (regular : StockRegular outer) (agree : StockAgreement depth first second) :
    StockAgreement (depth+1) (stockBlockStep bound outer first) (stockBlockStep bound outer second) :=
  stock_x_mul_contraction depth bound _ _ (stock_compose_causal depth bound outer first second regular agree)

theorem stock_block_fixed (bound : Nat) (outer : CycleStock) (regular : StockRegular outer) :
    stockBlockStep bound outer (stockIterate (stockBlockStep bound outer) (bound+1))=
      stockIterate (stockBlockStep bound outer) (bound+1) :=
  stock_contractive_fixed bound (stockBlockStep bound outer) (stock_block_step_bounded bound outer)
    (fun depth first second agree => stock_block_step_contraction depth bound outer first second regular agree)

theorem stock_block_unique (bound : Nat) (outer candidate : CycleStock) (regular : StockRegular outer)
    (fixed : stockBlockStep bound outer candidate=candidate) :
    candidate=stockIterate (stockBlockStep bound outer) (bound+1) :=
  stock_contractive_unique bound (stockBlockStep bound outer) (stock_block_step_bounded bound outer)
    (fun depth first second agree => stock_block_step_contraction depth bound outer first second regular agree)
    candidate fixed

end ReducibleFlow.Statement
