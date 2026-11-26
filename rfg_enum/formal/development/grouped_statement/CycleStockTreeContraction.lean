module
public import CycleStockCausality
public import FiniteContraction

/-! Actual one-degree contraction of the tree producer, and its unique
bounded fixed point. No contraction hypothesis is supplied by a caller. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

theorem stock_window_mul_bounded (bound : Nat) (left right : CycleStock) :
    stockWindow (bound+1) (stockMul bound left right)=stockMul bound left right := by
  apply stock_observe_injective
  funext observe
  rw [stock_window_observe]
  simp only [stock_observe_mul,cMul]
  apply congrArg (stockObserve left)
  funext p
  apply congrArg (stockObserve right)
  funext q
  simp only [sorted_mass_list_total,List.sum_append]
  by_cases within : p.sum+q.sum≤bound
  · simp [within,show p.sum+q.sum<bound+1 by omega]
  · simp [within]

theorem stock_mul_degree_bound (bound : Nat) (left right : CycleStock) :
    StockDegreeBound bound (stockMul bound left right) := by
  have bounded := stock_window_bound bound (stockMul bound left right)
  rwa [stock_window_mul_bounded] at bounded

theorem stock_window_positive_mul (depth bound : Nat) (left right : CycleStock)
    (positive : stockWindow 1 left=0) :
    stockWindow (depth+1) (stockMul bound left right)=
      stockWindow (depth+1) (stockMul bound left (stockWindow depth right)) := by
  apply stock_observe_injective
  funext observe
  rw [stock_window_observe,stock_window_observe]
  simp only [stock_observe_mul,cMul]
  change left.sum (fun p a => a*stockObserve right (fun q => if p.sum+q.sum≤bound then
      (if (sortedMassList (p++q)).sum<depth+1 then observe (sortedMassList (p++q)) else 0) else 0))=
    left.sum (fun p a => a*stockObserve (stockWindow depth right) (fun q => if p.sum+q.sum≤bound then
      (if (sortedMassList (p++q)).sum<depth+1 then observe (sortedMassList (p++q)) else 0) else 0))
  apply Finset.sum_congr rfl
  intro p member
  dsimp only
  have massPositive : 0<p.sum := by
    by_contra nonpositive
    have massZero : p.sum=0 := by omega
    have zero := congrArg (fun stock : CycleStock => stock p) positive
    rw [stock_window_apply] at zero
    have coefficientZero : left p=0 := by simpa [massZero] using zero
    exact (Finsupp.mem_support_iff.mp member) coefficientZero
  apply congrArg (fun value : Rat => left p*value)
  rw [stock_window_observe]
  apply congrArg (stockObserve right)
  funext q
  dsimp only
  simp only [sorted_mass_list_total,List.sum_append]
  by_cases small : q.sum<depth
  · simp [small]
  · simp [small,show ¬p.sum+q.sum<depth+1 by omega]

theorem stock_positive_mul_agreement (depth bound : Nat) (left₁ left₂ right₁ right₂ : CycleStock)
    (positive₁ : stockWindow 1 left₁=0) (positive₂ : stockWindow 1 left₂=0)
    (leftAgree : StockAgreement (depth+1) left₁ left₂) (rightAgree : StockAgreement depth right₁ right₂) :
    StockAgreement (depth+1) (stockMul bound left₁ right₁) (stockMul bound left₂ right₂) := by
  unfold StockAgreement at *
  calc
    stockWindow (depth+1) (stockMul bound left₁ right₁)=
        stockWindow (depth+1) (stockMul bound left₁ (stockWindow depth right₁)) :=
      stock_window_positive_mul depth bound left₁ right₁ positive₁
    _=stockWindow (depth+1) (stockMul bound left₁ (stockWindow depth right₂)) := by rw [rightAgree]
    _=stockWindow (depth+1) (stockMul bound left₂ (stockWindow depth right₂)) :=
      stock_mul_causal (depth+1) bound _ _ _ _ leftAgree rfl
    _=stockWindow (depth+1) (stockMul bound left₂ right₂) :=
      (stock_window_positive_mul depth bound left₂ right₂ positive₂).symm

def stockTreeCore (bound : Nat) (tree : CycleStock) : CycleStock :=
  stockAdd bound [stockScale bound 2 (stockSet bound tree),stockScale bound (-1) (stockAtom [] 1)]

def stockTreeChild (bound : Nat) (tree : CycleStock) : CycleStock :=
  stockAdd bound [stockScale bound 2 (stockSet bound tree),
    stockScale bound (-1) (stockAtom [] 1),stockScale bound (-1) tree]

theorem stock_tree_core_causal (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockTreeCore bound first) (stockTreeCore bound second) := by
  have term := stock_scale_causal depth bound 2 _ _ (stock_set_causal depth bound first second agree)
  unfold stockTreeCore
  apply stock_add_causal
  unfold StockAgreement at term
  simp only [List.map_cons,List.map_nil,term]

theorem stock_tree_child_causal (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement depth (stockTreeChild bound first) (stockTreeChild bound second) := by
  have term := stock_scale_causal depth bound 2 _ _ (stock_set_causal depth bound first second agree)
  have last := stock_scale_causal depth bound (-1) first second agree
  unfold stockTreeChild
  apply stock_add_causal
  unfold StockAgreement at term last
  simp only [List.map_cons,List.map_nil,term,last]

theorem stock_x_mul_positive (bound : Nat) (stock : CycleStock) :
    stockWindow 1 (stockMul bound (stockAtom [1] 1) stock)=0 := by
  rw [show (1 : Nat)=0+1 by rfl,stock_window_x_mul]
  simp [stockWindow,stockMul,stockCut]

theorem stock_tree_step_contraction (depth bound : Nat) (first second : CycleStock)
    (agree : StockAgreement depth first second) :
    StockAgreement (depth+1) (stockTreeStep bound first) (stockTreeStep bound second) := by
  change StockAgreement (depth+1)
    (stockMul bound (stockMul bound (stockAtom [1] 1) (stockTreeCore bound first)) (stockTreeChild bound first))
    (stockMul bound (stockMul bound (stockAtom [1] 1) (stockTreeCore bound second)) (stockTreeChild bound second))
  exact stock_positive_mul_agreement depth bound _ _ _ _ (stock_x_mul_positive bound _)
    (stock_x_mul_positive bound _)
    (stock_x_mul_contraction depth bound _ _ (stock_tree_core_causal depth bound first second agree))
    (stock_tree_child_causal depth bound first second agree)

theorem stock_tree_step_bounded (bound : Nat) (tree : CycleStock) :
    StockDegreeBound bound (stockTreeStep bound tree) :=
  stock_mul_degree_bound bound _ _

abbrev BoundedCycleStock (bound : Nat) := {stock : CycleStock // StockDegreeBound bound stock}

def boundedStockTreeStep (bound : Nat) (tree : BoundedCycleStock bound) : BoundedCycleStock bound :=
  ⟨stockTreeStep bound tree.val,stock_tree_step_bounded bound tree.val⟩

def boundedStockZero (bound : Nat) : BoundedCycleStock bound :=
  ⟨0,by intro word beyond; rfl⟩

theorem bounded_stock_tree_picard (bound fuel : Nat) :
    (finitePicard (boundedStockTreeStep bound) (boundedStockZero bound) fuel).val=
      stockIterate (stockTreeStep bound) fuel := by
  induction fuel with
  | zero => rfl
  | succ fuel ih =>
    change stockTreeStep bound (finitePicard (boundedStockTreeStep bound) (boundedStockZero bound) fuel).val=
      stockTreeStep bound (stockIterate (stockTreeStep bound) fuel)
    rw [ih]

theorem stock_tree_fixed (bound : Nat) :
    stockTreeStep bound (stockIterate (stockTreeStep bound) (bound+1))=
      stockIterate (stockTreeStep bound) (bound+1) := by
  have fixed := finite_picard_fixed
    (fun depth (first second : BoundedCycleStock bound) => StockAgreement depth first.val second.val)
    (boundedStockTreeStep bound)
    (by intro first second; rfl)
    (by intro depth first second agree; exact stock_tree_step_contraction depth bound _ _ agree)
    (bound+1)
    (by intro first second agree; exact Subtype.ext (stock_window_separated bound _ _ first.property second.property agree))
    (boundedStockZero bound)
  have values := congrArg Subtype.val fixed
  change stockTreeStep bound (finitePicard (boundedStockTreeStep bound) (boundedStockZero bound) (bound+1)).val=
    (finitePicard (boundedStockTreeStep bound) (boundedStockZero bound) (bound+1)).val at values
  simpa only [bounded_stock_tree_picard] using values

theorem stock_tree_unique (bound : Nat) (candidate : CycleStock)
    (bounded : StockDegreeBound bound candidate) (fixed : stockTreeStep bound candidate=candidate) :
    candidate=stockIterate (stockTreeStep bound) (bound+1) := by
  have unique := finite_picard_unique
    (fun depth (first second : BoundedCycleStock bound) => StockAgreement depth first.val second.val)
    (boundedStockTreeStep bound)
    (by intro first second; rfl)
    (by intro depth first second agree; exact stock_tree_step_contraction depth bound _ _ agree)
    (bound+1)
    (by intro first second agree; exact Subtype.ext (stock_window_separated bound _ _ first.property second.property agree))
    (boundedStockZero bound) ⟨candidate,bounded⟩ (Subtype.ext fixed)
  simpa only [bounded_stock_tree_picard] using congrArg Subtype.val unique

end ReducibleFlow.Statement
