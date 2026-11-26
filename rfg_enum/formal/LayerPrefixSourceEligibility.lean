module
public import LayerPrefixSourceRowSieve

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def layerRegimePreviousOpen : LayerIncomingRegime → Prop
  | .unconstrained _ => True
  | _ => False

def layerRegimeOlderOpen : LayerIncomingRegime → Prop
  | .unconstrained _ => True
  | .pinned _ => True
  | _ => False

theorem layer_prefix_previous_source_allowed (plan : LayerPrefixPlan C F)
    (regimes : LayerPlacedNode plan → LayerIncomingRegime) (f : F) (target : LayerPlacedNode plan)
    (active : 0 < plan.position (.inr f))
    (previous : plan.position (.inr f) + 1 = plan.position target.val)
    (ordinary : plan.ret ≠ some f) :
    LayerRegimeFreeAllowed (layerPrefixProfile plan) regimes f target ↔
      layerRegimePreviousOpen (regimes target) := by
  have earlier : plan.position (.inr f) < plan.position target.val := by omega
  cases shape : regimes target with
  | first => simp [LayerRegimeFreeAllowed, shape, layerRegimePreviousOpen]
  | unconstrained direct =>
    simp [LayerRegimeFreeAllowed, shape, layerRegimePreviousOpen, layerPrefixProfile,
      active, earlier, ordinary]
  | pinned direct =>
    simp [LayerRegimeFreeAllowed, shape, layerRegimePreviousOpen, layerPrefixProfile,
      active, previous]
  | singleton => simp [LayerRegimeFreeAllowed, shape, layerRegimePreviousOpen]

theorem layer_prefix_older_source_allowed (plan : LayerPrefixPlan C F)
    (regimes : LayerPlacedNode plan → LayerIncomingRegime) (f : F) (target : LayerPlacedNode plan)
    (active : 0 < plan.position (.inr f))
    (older : plan.position (.inr f) + 1 < plan.position target.val)
    (ordinary : plan.ret ≠ some f) :
    LayerRegimeFreeAllowed (layerPrefixProfile plan) regimes f target ↔
      layerRegimeOlderOpen (regimes target) := by
  have earlier : plan.position (.inr f) < plan.position target.val := by omega
  have notPrevious : plan.position (.inr f) + 1 ≠ plan.position target.val := by omega
  cases shape : regimes target with
  | first => simp [LayerRegimeFreeAllowed, shape, layerRegimeOlderOpen]
  | unconstrained direct =>
    simp [LayerRegimeFreeAllowed, shape, layerRegimeOlderOpen, layerPrefixProfile,
      active, earlier, ordinary]
  | pinned direct =>
    simp [LayerRegimeFreeAllowed, shape, layerRegimeOlderOpen, layerPrefixProfile,
      active, earlier, ordinary, notPrevious]
  | singleton => simp [LayerRegimeFreeAllowed, shape, layerRegimeOlderOpen]

theorem layer_prefix_return_source_never_allowed (plan : LayerPrefixPlan C F)
    (regimes : LayerPlacedNode plan → LayerIncomingRegime) (f : F) (isReturn : plan.ret = some f)
    (target : LayerPlacedNode plan) :
    ¬ LayerRegimeFreeAllowed (layerPrefixProfile plan) regimes f target :=
  fun allowed => allowed.1.2.2 isReturn

theorem layer_prefix_not_earlier_source_never_allowed (plan : LayerPrefixPlan C F)
    (regimes : LayerPlacedNode plan → LayerIncomingRegime) (f : F) (target : LayerPlacedNode plan)
    (notEarlier : plan.position target.val ≤ plan.position (.inr f)) :
    ¬ LayerRegimeFreeAllowed (layerPrefixProfile plan) regimes f target := by
  intro allowed
  have earlier := allowed.1.2.1
  omega

end ReducibleFlow.Formal

