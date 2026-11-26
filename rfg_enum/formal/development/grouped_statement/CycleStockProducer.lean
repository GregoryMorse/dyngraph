module
public import CycleStockOperations

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def stockFunctionalOperands (o : CycleStockOperands) : CycleFunctionalOperands :=
  ⟨stockObserve o.tree,stockObserve o.forest,stockObserve o.cone,stockObserve o.child,
   stockObserve o.marked,stockObserve o.product,stockObserve o.phi,stockObserve o.block,stockObserve o.rooted⟩

theorem stock_tree_step_bridge (bound : Nat) (tree : CycleStock) :
    stockObserve (stockTreeStep bound tree)=cTreeStep bound (stockObserve tree) := by
  simp only [stockTreeStep,cTreeStep,stock_observe_mul,stock_observe_add_list,
    List.map_cons,List.map_nil,stock_observe_scale,stock_observe_set,stock_observe_one,stock_observe_x]

/-- Every operand of the complete closed producer is preserved at every
cutoff and for every rational observation, not merely selected coefficients. -/
theorem stock_operands_bridge (bound : Nat) :
    stockFunctionalOperands (stockOperands bound)=cOperands bound := by
  let tree := stockIterate (stockTreeStep bound) (bound+1)
  let forest := stockSet bound tree
  let cone := stockMul bound (stockAtom [1] 1)
    (stockAdd bound [stockScale bound 2 forest,stockScale bound (-1) (stockAtom [] 1)])
  let child := stockAdd bound [stockScale bound 2 forest,
    stockScale bound (-1) (stockAtom [] 1),stockScale bound (-1) tree]
  let nativeTree := cIterate (cTreeStep bound) (bound+1)
  let nativeForest := cSet bound nativeTree
  let nativeCone := cMul bound cX (cAdd bound [cScale bound 2 nativeForest,cScale bound (-1) cOne])
  let nativeChild := cAdd bound [cScale bound 2 nativeForest,cScale bound (-1) cOne,cScale bound (-1) nativeTree]
  have treeSame : stockObserve tree=nativeTree :=
    stock_observe_iterate (stockTreeStep bound) (cTreeStep bound) (stock_tree_step_bridge bound) (bound+1)
  have forestSame : stockObserve forest=nativeForest := by
    dsimp only [forest,nativeForest]
    rw [stock_observe_set,treeSame]
  have coneSame : stockObserve cone=nativeCone := by
    simp only [cone,nativeCone,stock_observe_mul,stock_observe_add_list,List.map_cons,List.map_nil,
      stock_observe_scale,stock_observe_one,stock_observe_x,forestSame]
  have childSame : stockObserve child=nativeChild := by
    simp only [child,nativeChild,stock_observe_add_list,List.map_cons,List.map_nil,
      stock_observe_scale,stock_observe_one,forestSame,treeSame]
  let markedStep := fun m => stockAdd bound [cone,
    stockScale bound 2 (stockMul bound (stockMul bound (stockMul bound (stockAtom [1] 1) m) child) forest)]
  let nativeMarkedStep := fun m => cAdd bound [nativeCone,
    cScale bound 2 (cMul bound (cMul bound (cMul bound cX m) nativeChild) nativeForest)]
  have markedCommute : ∀ m, stockObserve (markedStep m)=nativeMarkedStep (stockObserve m) := by
    intro m
    simp only [markedStep,nativeMarkedStep,stock_observe_add_list,List.map_cons,List.map_nil,
      stock_observe_scale,stock_observe_mul,stock_observe_x,coneSame,childSame,forestSame]
  let marked := stockIterate markedStep (bound+1)
  let nativeMarked := cIterate nativeMarkedStep (bound+1)
  have markedSame : stockObserve marked=nativeMarked :=
    stock_observe_iterate markedStep nativeMarkedStep markedCommute (bound+1)
  let product := stockMul bound (stockMul bound marked child) forest
  let nativeProduct := cMul bound (cMul bound nativeMarked nativeChild) nativeForest
  have productSame : stockObserve product=nativeProduct := by
    simp only [product,nativeProduct,stock_observe_mul,markedSame,childSame,forestSame]
  let phi := stockAdd bound [forest,product]
  let nativePhi := cAdd bound [nativeForest,nativeProduct]
  have phiSame : stockObserve phi=nativePhi := by
    simp only [phi,nativePhi,stock_observe_add_list,List.map_cons,List.map_nil,forestSame,productSame]
  let blockStep := fun c => stockMul bound (stockAtom [1] 1) (stockCompose bound phi c)
  let nativeBlockStep := fun c => cMul bound cX (cCompose bound nativePhi c)
  have blockCommute : ∀ c, stockObserve (blockStep c)=nativeBlockStep (stockObserve c) := by
    intro c
    simp only [blockStep,nativeBlockStep,stock_observe_mul,stock_observe_compose,stock_observe_x,phiSame]
  let block := stockIterate blockStep (bound+1)
  let nativeBlock := cIterate nativeBlockStep (bound+1)
  have blockSame : stockObserve block=nativeBlock :=
    stock_observe_iterate blockStep nativeBlockStep blockCommute (bound+1)
  change (⟨stockObserve tree,stockObserve forest,stockObserve cone,stockObserve child,
    stockObserve marked,stockObserve product,stockObserve phi,stockObserve block,
    stockObserve (stockCompose bound forest block)⟩ : CycleFunctionalOperands)=
    ⟨nativeTree,nativeForest,nativeCone,nativeChild,nativeMarked,nativeProduct,nativePhi,nativeBlock,
      cCompose bound nativeForest nativeBlock⟩
  rw [stock_observe_compose,treeSame,forestSame,coneSame,childSame,markedSame,productSame,phiSame,blockSame]

end ReducibleFlow.Statement
