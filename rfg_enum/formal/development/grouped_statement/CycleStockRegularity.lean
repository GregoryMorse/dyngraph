module
public import CycleStockFixedPoints

/-! The concrete producer has positive cycle letters. This is distinct
from coefficient positivity: signed rational coefficients are allowed. -/
@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical

def StockRegular (stock : CycleStock) : Prop :=
  ∀ word, 0∈word → stock word=0

theorem stock_regular_support (stock : CycleStock) (regular : StockRegular stock)
    (word : List Nat) (member : word∈stock.support) : ¬0∈word := by
  intro bad
  exact (Finsupp.mem_support_iff.mp member) (regular word bad)

theorem stock_regular_zero : StockRegular 0 := by intro word bad; rfl

theorem stock_regular_atom (word : List Nat) (coefficient : Rat) (good : ¬0∈word) :
    StockRegular (stockAtom word coefficient) := by
  intro target bad
  have different : word≠target := by intro same; subst target; exact good bad
  simp [stockAtom,different]

theorem stock_regular_sum {A : Type} (input : A →₀ Rat) (term : A → Rat → CycleStock)
    (regular : ∀ a, a∈input.support → StockRegular (term a (input a))) :
    StockRegular (input.sum term) := by
  intro word bad
  rw [←stock_observe_coefficient,stock_observe_sum]
  apply Finset.sum_eq_zero
  intro a member
  dsimp only
  rw [stock_observe_coefficient]
  exact regular a member word bad

theorem stock_regular_add (first second : CycleStock) (firstRegular : StockRegular first)
    (secondRegular : StockRegular second) : StockRegular (first+second) := by
  intro word bad
  simp only [Finsupp.add_apply,firstRegular word bad,secondRegular word bad,add_zero]

theorem stock_regular_list_sum (stocks : List CycleStock)
    (regular : ∀ stock, stock∈stocks → StockRegular stock) : StockRegular stocks.sum := by
  induction stocks with
  | nil => exact stock_regular_zero
  | cons head tail ih =>
    exact stock_regular_add head tail.sum (regular head (by simp))
      (ih (fun stock member => regular stock (by simp [member])))

theorem stock_regular_cut (bound : Nat) (stock : CycleStock) (regular : StockRegular stock) :
    StockRegular (stockCut bound stock) := by
  unfold stockCut
  apply stock_regular_sum
  intro word member
  split_ifs
  · exact stock_regular_atom word _ (stock_regular_support stock regular word member)
  · exact stock_regular_zero

theorem stock_regular_raw_scale (scalar : Rat) (stock : CycleStock) (regular : StockRegular stock) :
    StockRegular (stockRawScale scalar stock) := by
  unfold stockRawScale
  apply stock_regular_sum
  intro word member
  exact stock_regular_atom word _ (stock_regular_support stock regular word member)

theorem stock_regular_scale (bound : Nat) (scalar : Rat) (stock : CycleStock) (regular : StockRegular stock) :
    StockRegular (stockScale bound scalar stock) :=
  stock_regular_raw_scale scalar _ (stock_regular_cut bound stock regular)

theorem stock_regular_add_list (bound : Nat) (stocks : List CycleStock)
    (regular : ∀ stock, stock∈stocks → StockRegular stock) : StockRegular (stockAdd bound stocks) := by
  apply stock_regular_list_sum
  intro stock member
  obtain ⟨original,originalMember,rfl⟩ := List.mem_map.mp member
  exact stock_regular_cut bound original (regular original originalMember)

theorem stock_regular_mul (bound : Nat) (left right : CycleStock)
    (leftRegular : StockRegular left) (rightRegular : StockRegular right) :
    StockRegular (stockMul bound left right) := by
  unfold stockMul
  apply stock_regular_sum
  intro p memberP
  apply stock_regular_sum
  intro q memberQ
  split_ifs
  · apply stock_regular_atom
    intro bad
    have original : 0∈p++q := (sorted_mass_list_permutation (p++q)).mem_iff.mp bad
    rcases List.mem_append.mp original with first | second
    · exact stock_regular_support left leftRegular p memberP first
    · exact stock_regular_support right rightRegular q memberQ second
  · exact stock_regular_zero

theorem stock_regular_power (bound power : Nat) (stock : CycleStock) (regular : StockRegular stock) :
    StockRegular (stockPower bound stock power) := by
  induction power with
  | zero => exact stock_regular_atom [] 1 (by simp)
  | succ power ih => exact stock_regular_mul bound _ _ ih regular

theorem stock_regular_exp (bound : Nat) (stock : CycleStock) (regular : StockRegular stock) :
    StockRegular (stockExp bound stock) := by
  apply stock_regular_list_sum
  intro value member
  obtain ⟨power,member,rfl⟩ := List.mem_map.mp member
  exact stock_regular_raw_scale _ _ (stock_regular_power bound power stock regular)

theorem stock_regular_adams (bound period : Nat) (positive : 0<period) (stock : CycleStock)
    (regular : StockRegular stock) : StockRegular (stockAdams bound period stock) := by
  unfold stockAdams
  apply stock_regular_sum
  intro word member
  split_ifs
  · apply stock_regular_atom
    intro bad
    obtain ⟨letter,memberLetter,zero⟩ := List.mem_map.mp bad
    rcases Nat.mul_eq_zero.mp zero with zero | zero
    · subst letter
      exact stock_regular_support stock regular word member memberLetter
    · omega
  · exact stock_regular_zero

theorem stock_regular_set_exponent (bound fuel : Nat) (stock : CycleStock) (regular : StockRegular stock) :
    StockRegular (stockSetExponent bound stock fuel) := by
  induction fuel with
  | zero => exact stock_regular_zero
  | succ fuel ih =>
    apply stock_regular_add_list
    intro value member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact ih
    · exact stock_regular_scale bound _ _ (stock_regular_adams bound (fuel+1) (by omega) stock regular)

theorem stock_regular_set (bound : Nat) (stock : CycleStock) (regular : StockRegular stock) :
    StockRegular (stockSet bound stock) :=
  stock_regular_exp bound _ (stock_regular_set_exponent bound bound stock regular)

theorem stock_regular_iterate (step : CycleStock → CycleStock)
    (preserves : ∀ stock, StockRegular stock → StockRegular (step stock)) (fuel : Nat) :
    StockRegular (stockIterate step fuel) := by
  induction fuel with
  | zero => exact stock_regular_zero
  | succ fuel ih => exact preserves _ ih

theorem stock_regular_tree_core (bound : Nat) (tree : CycleStock) (regular : StockRegular tree) :
    StockRegular (stockTreeCore bound tree) := by
  apply stock_regular_add_list
  intro value member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact stock_regular_scale bound _ _ (stock_regular_set bound tree regular)
  · exact stock_regular_scale bound _ _ (stock_regular_atom [] 1 (by simp))

theorem stock_regular_tree_child (bound : Nat) (tree : CycleStock) (regular : StockRegular tree) :
    StockRegular (stockTreeChild bound tree) := by
  apply stock_regular_add_list
  intro value member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · exact stock_regular_scale bound _ _ (stock_regular_set bound tree regular)
  · exact stock_regular_scale bound _ _ (stock_regular_atom [] 1 (by simp))
  · exact stock_regular_scale bound _ _ regular

theorem stock_regular_tree_step (bound : Nat) (tree : CycleStock) (regular : StockRegular tree) :
    StockRegular (stockTreeStep bound tree) :=
  stock_regular_mul bound _ _
    (stock_regular_mul bound _ _ (stock_regular_atom [1] 1 (by simp)) (stock_regular_tree_core bound tree regular))
    (stock_regular_tree_child bound tree regular)

theorem stock_regular_marked_step (bound : Nat) (cone child forest marked : CycleStock)
    (coneRegular : StockRegular cone) (childRegular : StockRegular child)
    (forestRegular : StockRegular forest) (markedRegular : StockRegular marked) :
    StockRegular (stockMarkedStep bound cone child forest marked) := by
  apply stock_regular_add_list
  intro value member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact coneRegular
  · exact stock_regular_scale bound _ _
      (stock_regular_mul bound _ _ (stock_regular_mul bound _ _
        (stock_regular_mul bound _ _ (stock_regular_atom [1] 1 (by simp)) markedRegular) childRegular) forestRegular)

theorem stock_producer_phi_regular (bound : Nat) : StockRegular (stockOperands bound).phi := by
  let tree := stockIterate (stockTreeStep bound) (bound+1)
  let forest := stockSet bound tree
  let child := stockTreeChild bound tree
  let cone := stockMul bound (stockAtom [1] 1) (stockTreeCore bound tree)
  let marked := stockIterate (stockMarkedStep bound cone child forest) (bound+1)
  have treeRegular : StockRegular tree := stock_regular_iterate _ (stock_regular_tree_step bound) _
  have forestRegular : StockRegular forest := stock_regular_set bound tree treeRegular
  have childRegular : StockRegular child := stock_regular_tree_child bound tree treeRegular
  have coneRegular : StockRegular cone := stock_regular_mul bound _ _
    (stock_regular_atom [1] 1 (by simp)) (stock_regular_tree_core bound tree treeRegular)
  have markedRegular : StockRegular marked := stock_regular_iterate _
    (fun value valueRegular => stock_regular_marked_step bound cone child forest value
      coneRegular childRegular forestRegular valueRegular) _
  change StockRegular (stockAdd bound [forest,stockMul bound (stockMul bound marked child) forest])
  apply stock_regular_add_list
  intro value member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact forestRegular
  · exact stock_regular_mul bound _ _ (stock_regular_mul bound _ _ markedRegular childRegular) forestRegular

end ReducibleFlow.Statement
