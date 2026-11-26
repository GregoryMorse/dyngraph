module
public import CachedBitCosts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u

def cachedProgramBitWork {Address : Type u} [DecidableEq Address]
    (model : CachedBitCostModel Address) (expression : Address → CachedIntExpr Address) :
    List Address → (Address → Int) → Nat
  | [], _ => 0
  | target :: rest, values => (expression target).bitWork model values +
      model.store target ((expression target).eval values) +
      cachedProgramBitWork model expression rest (cachedStore values target ((expression target).eval values))

def cachedProgramChargedNodes {Address : Type u} (expression : Address → CachedIntExpr Address) (cells : List Address) : Nat :=
  (cells.map (fun target => (expression target).nodes + 1)).sum

theorem cached_program_charged_nodes (Address : Type u) (expression : Address → CachedIntExpr Address) (cells : List Address) :
    cachedProgramChargedNodes expression cells = 2 * cachedProgramOperations expression cells + 2 * cells.length := by
  induction cells with
  | nil => rfl
  | cons target rest ih =>
    change (expression target).nodes + 1 + cachedProgramChargedNodes expression rest = _
    rw [cached_expression_nodes_operations, cached_program_operations_cons, ih, List.length_cons]
    omega

theorem cached_program_bit_work_bound {Address : Type u} [DecidableEq Address]
    (model : CachedBitCostModel Address) (domain : Address → Prop) (bits charge : Nat)
    (costs : CachedBitCostBound model domain bits charge) (expression : Address → CachedIntExpr Address)
    (cells : List Address) (values : Address → Int)
    (targets : ∀ target, target ∈ cells → domain target)
    (references : ∀ target, target ∈ cells → ∀ address, address ∈ (expression target).references → domain address)
    (fits : ∀ value, value ∈ cachedExecutionIntermediates expression cells values → IntegerFitsSignedBits value bits) :
    cachedProgramBitWork model expression cells values ≤ cachedProgramChargedNodes expression cells * charge := by
  induction cells generalizing values with
  | nil => exact Nat.zero_le _
  | cons target rest ih =>
    have headFits := fun value member => fits value (List.mem_append_left _ member)
    have expressionWork := cached_expression_bit_work_bound model domain bits charge costs (expression target) values
      (references target List.mem_cons_self) headFits
    have writeWork := costs.store target (targets target List.mem_cons_self) ((expression target).eval values)
      (headFits _ (cached_eval_is_intermediate (expression target) values))
    have tailWork := ih (cachedStore values target ((expression target).eval values))
      (fun address member => targets address (List.mem_cons.mpr (Or.inr member)))
      (fun address member => references address (List.mem_cons.mpr (Or.inr member)))
      (fun value member => fits value (List.mem_append_right _ member))
    change (expression target).bitWork model values + model.store target ((expression target).eval values) + _ ≤ _
    change _ ≤ ((expression target).nodes + 1 + cachedProgramChargedNodes expression rest) * charge
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    omega

end ReducibleFlow.Formal

