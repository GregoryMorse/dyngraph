module
public import CycleStockComposition
public import CycleStockPackages

/-! A complete arithmetic characterization of all nine producer operands.
The extra product equation is bookkeeping already satisfied by the original
producer, not a change to the original eight counting equations. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal

def CompleteCycleStockEquations (bound : Nat) (o : CycleStockOperands) : Prop :=
  CycleStockEquations bound o ∧
    o.product=stockMul bound (stockMul bound o.marked o.child) o.forest

theorem stock_operands_ext (first second : CycleStockOperands)
    (tree : first.tree=second.tree) (forest : first.forest=second.forest)
    (cone : first.cone=second.cone) (child : first.child=second.child)
    (marked : first.marked=second.marked) (product : first.product=second.product)
    (phi : first.phi=second.phi) (block : first.block=second.block)
    (rooted : first.rooted=second.rooted) : first=second := by
  cases first
  cases second
  congr

theorem stock_complete_equations (bound : Nat) :
    CompleteCycleStockEquations bound (stockOperands bound) :=
  ⟨stock_cardinal_cycle_package.equations bound,stock_product_evaluation bound⟩

theorem stock_equations_tree_fixed (bound : Nat) (o : CycleStockOperands)
    (equations : CycleStockEquations bound o) : stockTreeStep bound o.tree=o.tree := by
  rcases equations with ⟨forest,cone,child,tree,_⟩
  change stockMul bound
    (stockMul bound (stockAtom [1] 1)
      (stockAdd bound [stockScale bound 2 (stockSet bound o.tree),stockScale bound (-1) (stockAtom [] 1)]))
    (stockAdd bound [stockScale bound 2 (stockSet bound o.tree),
      stockScale bound (-1) (stockAtom [] 1),stockScale bound (-1) o.tree])=o.tree
  rw [←forest,←cone,←child]
  exact tree.symm

/-- No boundedness or regularity premise is hidden in this conclusion.
The equations bound their fixed points; the earlier operands determine the
actual regular outer stock used by the block equation. -/
theorem stock_complete_equations_unique (bound : Nat) (o : CycleStockOperands)
    (complete : CompleteCycleStockEquations bound o) : o=stockOperands bound := by
  let actual := stockOperands bound
  have treeEqual : o.tree=actual.tree :=
    stock_tree_unique_fixed bound o.tree (stock_equations_tree_fixed bound o complete.1)
  rcases complete with ⟨equations,product⟩
  rcases equations with ⟨forest,cone,child,tree,marked,phi,block,rooted⟩
  rcases stock_cardinal_cycle_package.equations bound with
    ⟨actualForest,actualCone,actualChild,actualTree,actualMarked,actualPhi,actualBlock,actualRooted⟩
  have forestEqual : o.forest=actual.forest := by
    rw [treeEqual] at forest
    exact forest.trans actualForest.symm
  have coneEqual : o.cone=actual.cone := by
    rw [forestEqual] at cone
    exact cone.trans actualCone.symm
  have childEqual : o.child=actual.child := by
    rw [forestEqual,treeEqual] at child
    exact child.trans actualChild.symm
  have markedFixed : stockMarkedStep bound actual.cone actual.child actual.forest o.marked=o.marked := by
    simpa only [stockMarkedStep,coneEqual,childEqual,forestEqual] using marked.symm
  have actualMarkedFixed : stockMarkedStep bound actual.cone actual.child actual.forest actual.marked=actual.marked :=
    actualMarked.symm
  have markedEqual : o.marked=actual.marked :=
    (stock_marked_unique bound actual.cone actual.child actual.forest o.marked markedFixed).trans
      (stock_marked_unique bound actual.cone actual.child actual.forest actual.marked actualMarkedFixed).symm
  have phiEqual : o.phi=actual.phi := by
    rw [forestEqual,markedEqual,childEqual] at phi
    exact phi.trans actualPhi.symm
  have blockFixed : stockBlockStep bound actual.phi o.block=o.block := by
    simpa only [stockBlockStep,phiEqual] using block.symm
  have actualBlockFixed : stockBlockStep bound actual.phi actual.block=actual.block := actualBlock.symm
  have regular : StockRegular actual.phi := stock_producer_phi_regular bound
  have blockEqual : o.block=actual.block :=
    (stock_block_unique bound actual.phi o.block regular blockFixed).trans
      (stock_block_unique bound actual.phi actual.block regular actualBlockFixed).symm
  have rootedEqual : o.rooted=actual.rooted := by
    rw [forestEqual,blockEqual] at rooted
    exact rooted.trans actualRooted.symm
  have productEqual : o.product=actual.product := by
    rw [markedEqual,childEqual,forestEqual] at product
    exact product.trans (stock_product_evaluation bound).symm
  exact stock_operands_ext o actual treeEqual forestEqual coneEqual childEqual markedEqual productEqual phiEqual blockEqual rootedEqual

theorem stock_complete_equations_iff (bound : Nat) (o : CycleStockOperands) :
    CompleteCycleStockEquations bound o ↔ o=stockOperands bound := by
  constructor
  · exact stock_complete_equations_unique bound o
  · intro same
    subst o
    exact stock_complete_equations bound

theorem stock_complete_equations_exists_unique (bound : Nat) :
    ∃! o : CycleStockOperands, CompleteCycleStockEquations bound o :=
  ⟨stockOperands bound,stock_complete_equations bound,
    fun candidate equations => stock_complete_equations_unique bound candidate equations⟩

/-- Characterizes the complete all-cutoff producer, not just one tested
coefficient or a finite table. The right side is the old concrete producer. -/
theorem stock_producer_characterization (producer : Nat → CycleStockOperands) :
    (∀ bound, CompleteCycleStockEquations bound (producer bound)) ↔ producer=stockOperands := by
  constructor
  · intro equations
    funext bound
    exact stock_complete_equations_unique bound (producer bound) (equations bound)
  · intro same
    subst producer
    exact stock_complete_equations

end ReducibleFlow.Statement
