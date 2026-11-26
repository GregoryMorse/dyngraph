module
public import CycleStockFiltration

/-! Cutoff causality for the concrete finite cycle-stock arithmetic.
These laws concern the explicit operations, not an assumed evaluator. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

def stockWindowHom (depth : Nat) : CycleStock →+ CycleStock where
  toFun := stockWindow depth
  map_zero' := by
    ext word
    simp [stock_window_apply]
  map_add' := by
    intro first second
    ext word
    simp only [stock_window_apply,Finsupp.add_apply]
    split_ifs <;> simp

theorem stock_window_list_sum (depth : Nat) (stocks : List CycleStock) :
    stockWindow depth stocks.sum=(stocks.map (stockWindow depth)).sum :=
  map_list_sum (stockWindowHom depth) stocks

theorem stock_window_cut (depth bound : Nat) (stock : CycleStock) :
    stockWindow depth (stockCut bound stock)=stockCut bound (stockWindow depth stock) := by
  apply stock_observe_injective
  funext observe
  rw [stock_window_observe,stock_observe_cut,stock_observe_cut,stock_window_observe]
  apply congrArg (stockObserve stock)
  funext word
  dsimp only
  split_ifs <;> rfl

theorem stock_window_raw_scale (depth : Nat) (scalar : Rat) (stock : CycleStock) :
    stockWindow depth (stockRawScale scalar stock)=stockRawScale scalar (stockWindow depth stock) := by
  apply stock_observe_injective
  funext observe
  simp only [stock_window_observe,stock_observe_raw_scale]

theorem stock_cut_causal (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockCut bound first) (stockCut bound second) := by
  unfold StockAgreement at *
  rw [stock_window_cut,stock_window_cut,agree]

theorem stock_scale_causal (depth bound : Nat) (scalar : Rat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockScale bound scalar first) (stockScale bound scalar second) := by
  unfold StockAgreement stockScale at *
  rw [stock_window_raw_scale,stock_window_raw_scale,stock_window_cut,stock_window_cut,agree]

theorem stock_add_causal (depth bound : Nat) (first second : List CycleStock)
    (agree : first.map (stockWindow depth)=second.map (stockWindow depth)) :
    StockAgreement depth (stockAdd bound first) (stockAdd bound second) := by
  unfold StockAgreement stockAdd
  simp only [stock_window_list_sum,List.map_map,Function.comp_def,stock_window_cut]
  simpa only [List.map_map,Function.comp_def] using
    congrArg (fun stocks : List CycleStock => (stocks.map (stockCut bound)).sum) agree

theorem stock_window_mul (depth bound : Nat) (left right : CycleStock) :
    stockWindow depth (stockMul bound left right)=
      stockWindow depth (stockMul bound (stockWindow depth left) (stockWindow depth right)) := by
  apply stock_observe_injective
  funext observe
  rw [stock_window_observe,stock_window_observe]
  simp only [stock_observe_mul,cMul]
  change stockObserve left (fun p => stockObserve right (fun q =>
      if p.sum+q.sum≤bound then
        (if (sortedMassList (p++q)).sum<depth then observe (sortedMassList (p++q)) else 0) else 0))=
    stockObserve (stockWindow depth left) (fun p => stockObserve (stockWindow depth right) (fun q =>
      if p.sum+q.sum≤bound then
        (if (sortedMassList (p++q)).sum<depth then observe (sortedMassList (p++q)) else 0) else 0))
  rw [stock_window_observe]
  apply congrArg (stockObserve left)
  funext p
  dsimp only
  by_cases small : p.sum<depth
  · simp only [small,ite_true,stock_window_observe]
    apply congrArg (stockObserve right)
    funext q
    simp only [sorted_mass_list_total,List.sum_append]
    by_cases other : q.sum<depth
    · simp [other]
    · simp [other,show ¬p.sum+q.sum<depth by omega]
  · simp only [small,ite_false]
    have zero : (fun q : List Nat => if p.sum+q.sum≤bound then
        (if (sortedMassList (p++q)).sum<depth then observe (sortedMassList (p++q)) else 0) else 0)=
        fun _ => 0 := by
      funext q
      simp [sorted_mass_list_total,List.sum_append,show ¬p.sum+q.sum<depth by omega]
    rw [zero,stock_observe_zero_weight]

theorem stock_mul_causal (depth bound : Nat) (left₁ left₂ right₁ right₂ : CycleStock)
    (leftAgree : StockAgreement depth left₁ left₂) (rightAgree : StockAgreement depth right₁ right₂) :
    StockAgreement depth (stockMul bound left₁ right₁) (stockMul bound left₂ right₂) := by
  unfold StockAgreement at *
  calc
    stockWindow depth (stockMul bound left₁ right₁)=
        stockWindow depth (stockMul bound (stockWindow depth left₁) (stockWindow depth right₁)) :=
      stock_window_mul depth bound left₁ right₁
    _=stockWindow depth (stockMul bound (stockWindow depth left₂) (stockWindow depth right₂)) := by
      rw [leftAgree,rightAgree]
    _=stockWindow depth (stockMul bound left₂ right₂) := (stock_window_mul depth bound left₂ right₂).symm

theorem stock_power_causal (depth bound power : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockPower bound first power) (stockPower bound second power) := by
  induction power with
  | zero => rfl
  | succ power ih => exact stock_mul_causal depth bound _ _ _ _ ih agree

theorem stock_exp_causal (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockExp bound first) (stockExp bound second) := by
  unfold StockAgreement stockExp
  simp only [stock_window_list_sum,List.map_map,Function.comp_def,stock_window_raw_scale]
  congr 1
  apply List.map_congr_left
  intro power member
  exact congrArg (stockRawScale (mkRat 1 power.factorial))
    (stock_power_causal depth bound power first second agree)

theorem stock_map_period_sum (word : List Nat) (period : Nat) :
    (word.map (fun d => d*period)).sum=word.sum*period := by
  induction word with
  | nil => simp
  | cons head tail ih => simp [ih,Nat.add_mul]

theorem stock_window_adams (depth bound period : Nat) (positive : 0<period) (stock : CycleStock) :
    stockWindow depth (stockAdams bound period stock)=
      stockWindow depth (stockAdams bound period (stockWindow depth stock)) := by
  apply stock_observe_injective
  funext observe
  rw [stock_window_observe,stock_window_observe]
  simp only [stock_observe_adams,cAdams]
  change stockObserve stock (fun word => if word.sum*period≤bound then
      (if (word.map (fun d => d*period)).sum<depth then observe (word.map (fun d => d*period)) else 0) else 0)=
    stockObserve (stockWindow depth stock) (fun word => if word.sum*period≤bound then
      (if (word.map (fun d => d*period)).sum<depth then observe (word.map (fun d => d*period)) else 0) else 0)
  rw [stock_window_observe]
  apply congrArg (stockObserve stock)
  funext word
  dsimp only
  rw [stock_map_period_sum]
  by_cases small : word.sum<depth
  · simp [small]
  · have growth : word.sum≤word.sum*period := by
      simpa using Nat.mul_le_mul_left word.sum (show 1≤period by omega)
    simp [small,show ¬word.sum*period<depth by omega]

theorem stock_adams_causal (depth bound period : Nat) (positive : 0<period) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockAdams bound period first) (stockAdams bound period second) := by
  unfold StockAgreement at *
  calc
    stockWindow depth (stockAdams bound period first)=
        stockWindow depth (stockAdams bound period (stockWindow depth first)) :=
      stock_window_adams depth bound period positive first
    _=stockWindow depth (stockAdams bound period (stockWindow depth second)) := by rw [agree]
    _=stockWindow depth (stockAdams bound period second) :=
      (stock_window_adams depth bound period positive second).symm

theorem stock_set_exponent_causal (depth bound fuel : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockSetExponent bound first fuel) (stockSetExponent bound second fuel) := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change StockAgreement depth
      (stockAdd bound [stockSetExponent bound first fuel,
        stockScale bound (mkRat 1 (fuel+1)) (stockAdams bound (fuel+1) first)])
      (stockAdd bound [stockSetExponent bound second fuel,
        stockScale bound (mkRat 1 (fuel+1)) (stockAdams bound (fuel+1) second)])
    apply stock_add_causal
    have term := stock_scale_causal depth bound (mkRat 1 (fuel+1)) _ _
      (stock_adams_causal depth bound (fuel+1) (by omega) first second agree)
    unfold StockAgreement at ih term
    simp only [List.map_cons,List.map_nil,ih,term]

theorem stock_set_causal (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockSet bound first) (stockSet bound second) :=
  stock_exp_causal depth bound _ _ (stock_set_exponent_causal depth bound bound first second agree)

end ReducibleFlow.Statement
