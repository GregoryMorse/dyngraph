module
/- Complete terminal equality under the unchanged internal-state domain. -/
public import DenseHistogramTerminalModels
public import DenseHistogramEscapePackages
public import RefinedTransferTerminal

@[expose] public section
noncomputable section
namespace ReducibleFlow.Statement
open ReducibleFlow.Formal
open Classical
universe u

theorem dense_terminal_value_native {C : Type u} (cones : FiniteListing C)
    (focus : C → Option C) (width : Nat) (cache : LayerRefinedProductionCacheData C)
    (valid : LayerRefinedProductionCacheValid cones focus width cache) key histogram :
    denseTerminalValue cones width (denseRefinedEncode cache) key histogram=
      refinedTerminalValue cones cache key histogram := by
  have bounded := layer_refined_production_classes_bound_mono _ _ width valid.degreeBound (Nat.sub_le _ _)
  have plain := dense_refined_plain_encode width cache bounded
  unfold denseTerminalValue refinedTerminalValue
  rw [plain]
  split
  · dsimp only [denseRefinedEncode]
    rw [dense_terminal_escape_native width cache.previousPhysical cache.olderPhysical
      valid.positive valid.unique bounded]
    rfl
  · rfl

end ReducibleFlow.Statement
