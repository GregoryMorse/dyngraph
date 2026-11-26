module
public import LabeledCachedOperandBounds

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

structure CachedBitCostModel (Address : Type u) where
  literal : Int → Nat
  read : Address → Int → Nat
  store : Address → Int → Nat
  add : Int → Int → Nat
  sub : Int → Int → Nat
  mul : Int → Int → Nat

structure CachedBitCostBound {Address : Type u} (model : CachedBitCostModel Address)
    (domain : Address → Prop) (bits charge : Nat) : Prop where
  literal : ∀ value, IntegerFitsSignedBits value bits → model.literal value ≤ charge
  read : ∀ address, domain address → ∀ value, IntegerFitsSignedBits value bits → model.read address value ≤ charge
  store : ∀ address, domain address → ∀ value, IntegerFitsSignedBits value bits → model.store address value ≤ charge
  add : ∀ first second, IntegerFitsSignedBits first bits → IntegerFitsSignedBits second bits → model.add first second ≤ charge
  sub : ∀ first second, IntegerFitsSignedBits first bits → IntegerFitsSignedBits second bits → model.sub first second ≤ charge
  mul : ∀ first second, IntegerFitsSignedBits first bits → IntegerFitsSignedBits second bits → model.mul first second ≤ charge

def CachedIntExpr.nodes {Address : Type u} : CachedIntExpr Address → Nat
  | .literal _ => 1
  | .read _ => 1
  | .add first second => first.nodes + second.nodes + 1
  | .sub first second => first.nodes + second.nodes + 1
  | .mul first second => first.nodes + second.nodes + 1

def CachedIntExpr.bitWork {Address : Type u} (model : CachedBitCostModel Address) (values : Address → Int) :
    CachedIntExpr Address → Nat
  | .literal value => model.literal value
  | .read address => model.read address (values address)
  | .add first second => first.bitWork model values + second.bitWork model values +
      model.add (first.eval values) (second.eval values)
  | .sub first second => first.bitWork model values + second.bitWork model values +
      model.sub (first.eval values) (second.eval values)
  | .mul first second => first.bitWork model values + second.bitWork model values +
      model.mul (first.eval values) (second.eval values)

theorem cached_expression_nodes_operations {Address : Type u} (expression : CachedIntExpr Address) :
    expression.nodes = 2 * expression.operations + 1 := by
  induction expression with
  | literal value => rfl
  | read address => rfl
  | add first second ihFirst ihSecond => simp only [CachedIntExpr.nodes, CachedIntExpr.operations, ihFirst, ihSecond]; omega
  | sub first second ihFirst ihSecond => simp only [CachedIntExpr.nodes, CachedIntExpr.operations, ihFirst, ihSecond]; omega
  | mul first second ihFirst ihSecond => simp only [CachedIntExpr.nodes, CachedIntExpr.operations, ihFirst, ihSecond]; omega

theorem cached_expression_bit_work_bound {Address : Type u}
    (model : CachedBitCostModel Address) (domain : Address → Prop) (bits charge : Nat)
    (costs : CachedBitCostBound model domain bits charge) (expression : CachedIntExpr Address) (values : Address → Int)
    (references : ∀ address, address ∈ expression.references → domain address)
    (fits : ∀ value, value ∈ expression.intermediates values → IntegerFitsSignedBits value bits) :
    expression.bitWork model values ≤ expression.nodes * charge := by
  induction expression with
  | literal value =>
    simpa only [CachedIntExpr.bitWork, CachedIntExpr.nodes, Nat.one_mul] using
      costs.literal value (fits value List.mem_cons_self)
  | read address =>
    simpa only [CachedIntExpr.bitWork, CachedIntExpr.nodes, Nat.one_mul] using
      costs.read address (references address List.mem_cons_self) (values address) (fits (values address) List.mem_cons_self)
  | add first second ihFirst ihSecond =>
    have leftFits := fun value member => fits value (List.mem_cons.mpr (Or.inr (List.mem_append_left _ member)))
    have rightFits := fun value member => fits value (List.mem_cons.mpr (Or.inr (List.mem_append_right _ member)))
    have left := ihFirst (fun address member => references address (List.mem_append_left _ member)) leftFits
    have right := ihSecond (fun address member => references address (List.mem_append_right _ member)) rightFits
    have operation := costs.add (first.eval values) (second.eval values)
      (leftFits _ (cached_eval_is_intermediate first values)) (rightFits _ (cached_eval_is_intermediate second values))
    simp only [CachedIntExpr.bitWork, CachedIntExpr.nodes, Nat.add_mul, Nat.one_mul]
    omega
  | sub first second ihFirst ihSecond =>
    have leftFits := fun value member => fits value (List.mem_cons.mpr (Or.inr (List.mem_append_left _ member)))
    have rightFits := fun value member => fits value (List.mem_cons.mpr (Or.inr (List.mem_append_right _ member)))
    have left := ihFirst (fun address member => references address (List.mem_append_left _ member)) leftFits
    have right := ihSecond (fun address member => references address (List.mem_append_right _ member)) rightFits
    have operation := costs.sub (first.eval values) (second.eval values)
      (leftFits _ (cached_eval_is_intermediate first values)) (rightFits _ (cached_eval_is_intermediate second values))
    simp only [CachedIntExpr.bitWork, CachedIntExpr.nodes, Nat.add_mul, Nat.one_mul]
    omega
  | mul first second ihFirst ihSecond =>
    have leftFits := fun value member => fits value (List.mem_cons.mpr (Or.inr (List.mem_append_left _ member)))
    have rightFits := fun value member => fits value (List.mem_cons.mpr (Or.inr (List.mem_append_right _ member)))
    have left := ihFirst (fun address member => references address (List.mem_append_left _ member)) leftFits
    have right := ihSecond (fun address member => references address (List.mem_append_right _ member)) rightFits
    have operation := costs.mul (first.eval values) (second.eval values)
      (leftFits _ (cached_eval_is_intermediate first values)) (rightFits _ (cached_eval_is_intermediate second values))
    simp only [CachedIntExpr.bitWork, CachedIntExpr.nodes, Nat.add_mul, Nat.one_mul]
    omega

end ReducibleFlow.Formal

