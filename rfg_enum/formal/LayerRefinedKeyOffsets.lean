module
public import LayerPlainKeyOffsets
public import LayerRawReturnInvariant

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

/-- Reset only emitted direct-edge counters. Degree and return-shot
coordinates remain available to the refined terminal histogram. -/
def layerRelativeRefinedValue (value : LayerTrackedValues F) : LayerTrackedValues F :=
  ⟨0, 0, value.degree, value.returnShots⟩

def layerAddRefinedKeyCounters (direct returnDirect : Nat)
    (value : LayerTrackedValues F) : LayerTrackedValues F :=
  ⟨direct + value.direct, returnDirect + value.returnDirect,
    value.degree, value.returnShots⟩

theorem layer_refined_key_counters_restore (value : LayerTrackedValues F) :
    layerAddRefinedKeyCounters value.direct value.returnDirect
      (layerRelativeRefinedValue value) = value := by
  cases value
  rfl

theorem layer_refined_relative_idempotent (value : LayerTrackedValues F) :
    layerRelativeRefinedValue (layerRelativeRefinedValue value) =
      layerRelativeRefinedValue value := rfl

theorem layer_tracked_next_refined_key_add (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) (selected : LayerNextSelection plan)
    (config : LayerGoodNextConfiguration plan selected.val)
    (direct returnDirect : Nat) (value : LayerTrackedValues F) :
    layerTrackedNext cones frees plan selected config
      (layerAddRefinedKeyCounters direct returnDirect value) =
      layerAddRefinedKeyCounters direct returnDirect
        (layerTrackedNext cones frees plan selected config value) := by
  apply layer_tracked_values_ext
  · exact Nat.add_assoc _ _ _
  · exact Nat.add_assoc _ _ _
  · rfl
  · rfl

theorem layer_future_refined_key_add_accumulate (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (direct returnDirect : Nat) (value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) :
    layerFutureAccumulate cones frees layers plan
      (layerAddRefinedKeyCounters direct returnDirect value) path =
      layerAddRefinedKeyCounters direct returnDirect
        (layerFutureAccumulate cones frees layers plan value path) := by
  induction layers generalizing plan value with
  | zero => rfl
  | succ layers ih =>
    change layerFutureAccumulate cones frees layers (layerSelectionSuccessor plan path.fst)
      (layerTrackedNext cones frees plan path.fst path.snd.fst
        (layerAddRefinedKeyCounters direct returnDirect value)) path.snd.snd = _
    rw [layer_tracked_next_refined_key_add]
    exact ih (layerSelectionSuccessor plan path.fst)
      (layerTrackedNext cones frees plan path.fst path.snd.fst value) path.snd.snd

theorem layer_refined_terminal_weight_key_add (frees : FiniteListing F)
    (direct returnDirect : Nat) (value : LayerTrackedValues F)
    (histogram : (Nat × Bool) → Nat) :
    layerTrackedRefinedTerminalWeight frees
      (layerAddRefinedKeyCounters direct returnDirect value) histogram =
      layerTrackedRefinedTerminalWeight frees value histogram := rfl

theorem layer_refined_return_indegree_key_add (frees : FiniteListing F)
    (direct returnDirect : Nat) (value : LayerTrackedValues F) :
    layerTrackedReturnIndegree frees (layerAddRefinedKeyCounters direct returnDirect value) =
      layerTrackedReturnIndegree frees value := rfl

theorem layer_tracked_refined_key_add (frees : FiniteListing F)
    (direct returnDirect : Nat) (value : LayerTrackedValues F) :
    layerTrackedPlainKey frees (layerAddRefinedKeyCounters direct returnDirect value) =
      layerPlainKeyShift (direct, 0, layerDegreePositiveBit returnDirect)
        (layerTrackedPlainKey frees value) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · exact (Nat.zero_add _).symm
    · exact layer_degree_positive_bit_add _ _

theorem layer_future_relative_refined_key (cones : FiniteListing C) (frees : FiniteListing F)
    (layers : Nat) (plan : LayerPrefixPlan C F) (value : LayerTrackedValues F)
    (path : LayerFuturePath plan layers) :
    layerTrackedPlainKey frees (layerFutureAccumulate cones frees layers plan value path) =
      layerPlainKeyShift (value.direct, 0, layerDegreePositiveBit value.returnDirect)
        (layerTrackedPlainKey frees
          (layerFutureAccumulate cones frees layers plan (layerRelativeRefinedValue value) path)) := by
  have accumulated := (congrArg
    (fun start => layerFutureAccumulate cones frees layers plan start path)
    (layer_refined_key_counters_restore value).symm).trans
      (layer_future_refined_key_add_accumulate cones frees layers plan
        value.direct value.returnDirect (layerRelativeRefinedValue value) path)
  exact (congrArg (layerTrackedPlainKey frees) accumulated).trans
    (layer_tracked_refined_key_add frees _ _ _)

theorem layer_future_relative_refined_terminal_weight (cones : FiniteListing C)
    (frees : FiniteListing F) (layers : Nat) (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (path : LayerFuturePath plan layers)
    (histogram : (Nat × Bool) → Nat) :
    layerTrackedRefinedTerminalWeight frees
      (layerFutureAccumulate cones frees layers plan value path) histogram =
      layerTrackedRefinedTerminalWeight frees
        (layerFutureAccumulate cones frees layers plan (layerRelativeRefinedValue value) path)
        histogram := by
  have accumulated := (congrArg
    (fun start => layerFutureAccumulate cones frees layers plan start path)
    (layer_refined_key_counters_restore value).symm).trans
      (layer_future_refined_key_add_accumulate cones frees layers plan
        value.direct value.returnDirect (layerRelativeRefinedValue value) path)
  exact (congrArg (fun finalValue =>
    layerTrackedRefinedTerminalWeight frees finalValue histogram) accumulated).trans
      (layer_refined_terminal_weight_key_add frees _ _ _ _)

theorem layer_relative_refined_return_invariant (plan : LayerPrefixPlan C F)
    (value : LayerTrackedValues F) (valid : LayerReturnCounterInvariant plan value) :
    LayerReturnCounterInvariant plan (layerRelativeRefinedValue value) :=
  ⟨⟨Nat.zero_le _, fun _ => rfl⟩, valid.shots⟩

end ReducibleFlow.Formal

