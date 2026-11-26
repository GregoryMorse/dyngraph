module
public import CycleStockObservation

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem stock_observe_one : stockObserve (stockAtom [] 1)=cOne := by
  funext observe
  simp [stock_observe_atom,cOne]

theorem stock_observe_x : stockObserve (stockAtom [1] 1)=cX := by
  funext observe
  simp [stock_observe_atom,cX]

theorem stock_observe_add_list (bound : Nat) (stocks : List CycleStock) :
    stockObserve (stockAdd bound stocks)=cAdd bound (stocks.map stockObserve) := by
  funext observe
  simp only [stockAdd,stock_observe_list_sum,List.map_map,Function.comp_def,stock_observe_cut,cAdd]

theorem stock_observe_power (bound : Nat) (stock : CycleStock) (power : Nat) :
    stockObserve (stockPower bound stock power)=cPower bound (stockObserve stock) power := by
  induction power with
  | zero => exact stock_observe_one
  | succ power ih =>
    change stockObserve (stockMul bound (stockPower bound stock power) stock)=
      cMul bound (cPower bound (stockObserve stock) power) (stockObserve stock)
    rw [stock_observe_mul,ih]

theorem stock_observe_exp (bound : Nat) (stock : CycleStock) :
    stockObserve (stockExp bound stock)=cExp bound (stockObserve stock) := by
  funext observe
  simp only [stockExp,stock_observe_list_sum,List.map_map,Function.comp_def,
    stock_observe_raw_scale,stock_observe_power,cExp]

theorem stock_observe_adams (bound period : Nat) (stock : CycleStock) :
    stockObserve (stockAdams bound period stock)=cAdams bound period (stockObserve stock) := by
  funext observe
  rw [stockAdams,stock_observe_sum]
  change stock.sum (fun word coefficient => stockObserve
      (if word.sum*period≤bound then stockAtom (word.map (fun d => d*period)) coefficient else 0) observe)=
    stock.sum (fun word coefficient => coefficient*(if word.sum*period≤bound then observe (word.map (fun d => d*period)) else 0))
  apply Finset.sum_congr rfl
  intro word member
  dsimp only
  split_ifs <;> simp [stock_observe_atom,stock_observe_zero,cZero]

theorem stock_observe_set_exponent (bound : Nat) (stock : CycleStock) (fuel : Nat) :
    stockObserve (stockSetExponent bound stock fuel)=cSetExponent bound (stockObserve stock) fuel := by
  induction fuel with
  | zero => exact stock_observe_zero
  | succ fuel ih =>
    change stockObserve (stockAdd bound [stockSetExponent bound stock fuel,
      stockScale bound (mkRat 1 (fuel+1)) (stockAdams bound (fuel+1) stock)])=
      cAdd bound [cSetExponent bound (stockObserve stock) fuel,
        cScale bound (mkRat 1 (fuel+1)) (cAdams bound (fuel+1) (stockObserve stock))]
    simp only [stock_observe_add_list,List.map_cons,List.map_nil,stock_observe_scale,
      stock_observe_adams,ih]

theorem stock_observe_set (bound : Nat) (stock : CycleStock) :
    stockObserve (stockSet bound stock)=cSet bound (stockObserve stock) := by
  rw [stockSet,stock_observe_exp,stock_observe_set_exponent]
  rfl

theorem stock_observe_prefix_fold (bound : Nat) (stock : CycleStock) (word : List Nat)
    (initial : CycleStock) :
    stockObserve (word.foldl (fun previous period => stockMul bound previous (stockAdams bound period stock)) initial)=
      word.foldl (fun previous period => cMul bound previous (cAdams bound period (stockObserve stock))) (stockObserve initial) := by
  induction word generalizing initial with
  | nil => rfl
  | cons period word ih =>
    simpa only [List.foldl_cons,stock_observe_mul,stock_observe_adams] using
      ih (stockMul bound initial (stockAdams bound period stock))

theorem stock_observe_prefix (bound : Nat) (stock : CycleStock) (word : List Nat) :
    stockObserve (stockPrefix bound stock word)=cPrefix bound (stockObserve stock) word := by
  rw [stockPrefix,stock_observe_prefix_fold,stock_observe_one]
  rfl

theorem stock_observe_compose (bound : Nat) (outer inner : CycleStock) :
    stockObserve (stockCompose bound outer inner)=cCompose bound (stockObserve outer) (stockObserve inner) := by
  funext observe
  rw [stockCompose,stock_observe_sum]
  change outer.sum (fun word coefficient => stockObserve (stockRawScale coefficient (stockPrefix bound inner word)) observe)=
    outer.sum (fun word coefficient => coefficient*cPrefix bound (stockObserve inner) word observe)
  apply Finset.sum_congr rfl
  intro word member
  dsimp only
  rw [stock_observe_raw_scale,stock_observe_prefix]

/-- Generic finite-schedule transport. Both steps are explicit inputs to
this supporting law; the actual closed producer fixes them concretely. -/
theorem stock_observe_iterate (step : CycleStock → CycleStock) (native : CycleFunctional → CycleFunctional)
    (commute : ∀ stock, stockObserve (step stock)=native (stockObserve stock)) (fuel : Nat) :
    stockObserve (stockIterate step fuel)=cIterate native fuel := by
  induction fuel with
  | zero => exact stock_observe_zero
  | succ fuel ih =>
    change stockObserve (step (stockIterate step fuel))=native (cIterate native fuel)
    rw [commute,ih]

end ReducibleFlow.Statement
