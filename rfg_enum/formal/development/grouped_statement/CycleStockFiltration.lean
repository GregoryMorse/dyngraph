module
public import CycleStockOperations

/-! Exact degree filtration for the explicit coefficient representation.
No uniqueness claim about a concrete nonlinear cycle operator is assumed. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

def stockWindow (depth : Nat) (stock : CycleStock) : CycleStock :=
  if depth=0 then 0 else stockCut (depth-1) stock

def StockDegreeBound (bound : Nat) (stock : CycleStock) : Prop :=
  ∀ word, bound<word.sum → stock word=0

def StockAgreement (depth : Nat) (first second : CycleStock) : Prop :=
  stockWindow depth first=stockWindow depth second

theorem stock_observe_zero_weight (stock : CycleStock) :
    stockObserve stock (fun _ => 0)=0 := by simp [stockObserve]

theorem stock_window_observe (depth : Nat) (stock : CycleStock) :
    stockObserve (stockWindow depth stock)=
      fun observe => stockObserve stock (fun word => if word.sum<depth then observe word else 0) := by
  cases depth with
  | zero =>
    funext observe
    simp [stockWindow,stock_observe_zero,cZero,stockObserve]
  | succ depth =>
    change stockObserve (stockCut depth stock)=
      fun observe => stockObserve stock (fun word => if word.sum<depth+1 then observe word else 0)
    rw [stock_observe_cut]
    funext observe
    apply congrArg (stockObserve stock)
    funext word
    simp only [Nat.lt_succ_iff]

theorem stock_window_apply (depth : Nat) (stock : CycleStock) (word : List Nat) :
    stockWindow depth stock word=if word.sum<depth then stock word else 0 := by
  rw [←stock_observe_coefficient (stockWindow depth stock) word,stock_window_observe]
  dsimp only
  by_cases within : word.sum<depth
  · have callbacks : (fun target : List Nat => if target.sum<depth then
        (if target=word then (1 : Rat) else 0) else 0)=fun target => if target=word then 1 else 0 := by
      funext target
      by_cases same : target=word
      · subst target
        simp [within]
      · simp [same]
    rw [callbacks,stock_observe_coefficient]
    simp [within]
  · have callbacks : (fun target : List Nat => if target.sum<depth then
        (if target=word then (1 : Rat) else 0) else 0)=fun _ => 0 := by
      funext target
      by_cases same : target=word
      · subst target
        simp [within]
      · simp [same]
    rw [callbacks,stock_observe_zero_weight]
    simp [within]

theorem stock_window_idempotent (depth : Nat) (stock : CycleStock) :
    stockWindow depth (stockWindow depth stock)=stockWindow depth stock := by
  ext word
  simp only [stock_window_apply]
  split_ifs <;> rfl

theorem stock_window_bound (bound : Nat) (stock : CycleStock) :
    StockDegreeBound bound (stockWindow (bound+1) stock) := by
  intro word beyond
  rw [stock_window_apply]
  simp [show ¬word.sum<bound+1 by omega]

theorem stock_window_complete (bound : Nat) (stock : CycleStock) (bounded : StockDegreeBound bound stock) :
    stockWindow (bound+1) stock=stock := by
  ext word
  rw [stock_window_apply]
  split_ifs with within
  · rfl
  · exact (bounded word (by omega)).symm

theorem stock_window_separated (bound : Nat) (first second : CycleStock)
    (firstBound : StockDegreeBound bound first) (secondBound : StockDegreeBound bound second)
    (agree : StockAgreement (bound+1) first second) : first=second := by
  unfold StockAgreement at agree
  rw [stock_window_complete bound first firstBound,stock_window_complete bound second secondBound] at agree
  exact agree

/-- Multiplication by one distinguished vertex consumes exactly one
degree of lookahead. This is an actual operator law, not a presumed
contraction of the complete nonlinear eight-equation system. -/
theorem stock_window_x_mul (depth bound : Nat) (stock : CycleStock) :
    stockWindow (depth+1) (stockMul bound (stockAtom [1] 1) stock)=
      stockWindow (depth+1) (stockMul bound (stockAtom [1] 1) (stockWindow depth stock)) := by
  apply stock_observe_injective
  funext observe
  rw [stock_window_observe,stock_window_observe]
  simp only [stock_observe_mul,stock_observe_x,cMul,cX]
  change stockObserve stock (fun word => if 1+word.sum≤bound then
      (if (sortedMassList ([1]++word)).sum<depth+1 then observe (sortedMassList ([1]++word)) else 0) else 0)=
    stockObserve (stockWindow depth stock) (fun word => if 1+word.sum≤bound then
      (if (sortedMassList ([1]++word)).sum<depth+1 then observe (sortedMassList ([1]++word)) else 0) else 0)
  rw [stock_window_observe]
  apply congrArg (stockObserve stock)
  funext word
  simp only [sorted_mass_list_total,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]
  by_cases small : word.sum<depth
  · simp [small,show 1+word.sum<depth+1 by omega]
  · simp [small,show ¬1+word.sum<depth+1 by omega]

theorem stock_x_mul_contraction (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement (depth+1) (stockMul bound (stockAtom [1] 1) first)
      (stockMul bound (stockAtom [1] 1) second) := by
  unfold StockAgreement at *
  calc
    stockWindow (depth+1) (stockMul bound (stockAtom [1] 1) first)=
        stockWindow (depth+1) (stockMul bound (stockAtom [1] 1) (stockWindow depth first)) :=
      stock_window_x_mul depth bound first
    _=stockWindow (depth+1) (stockMul bound (stockAtom [1] 1) (stockWindow depth second)) :=
      congrArg (fun value => stockWindow (depth+1) (stockMul bound (stockAtom [1] 1) value)) agree
    _=stockWindow (depth+1) (stockMul bound (stockAtom [1] 1) second) :=
      (stock_window_x_mul depth bound second).symm

end ReducibleFlow.Statement
