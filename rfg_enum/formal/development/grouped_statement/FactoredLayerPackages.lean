module
public import FactoredLayerBridges

@[expose] public section
namespace ReducibleFlow.Statement
universe u v w

/-- Every weighted graph law and every boundary case is retained in both
directions; the old U/P/N implementation remains in the supporting corpus. -/
theorem factored_layer_specification_iff :
    FactoredLayerSpecification.{u,v,w} ↔ LayerSieveSpecification.{u,v,w} := by
  constructor
  · intro h
    constructor
    · intro C F profile bits
      rw [factored_layer_column_bridge]
      exact h.column profile bits
    · intro C F V vertices frees profiles weight
      rw [←factored_layer_kernel_bridge]
      exact h.configurations vertices frees profiles weight
    · intro C F cones frees plan weight
      rw [←factored_layer_prefix_bridge]
      exact h.prefixGraphs cones frees plan weight
    · intro C F cones frees plan weight
      rw [←factored_layer_row_prefix_bridge,←factored_layer_prefix_bridge]
      exact h.sourceRows cones frees plan weight
    · intro C F cones frees forest allowed ret weight portals
      rw [←factored_layer_whole_bridge]
      exact h.whole cones frees forest allowed ret weight portals
    · exact h.invalid
    · intro C F cones frees forest allowed ret weight
      rw [←factored_layer_evaluator_bridge]
      exact h.evaluator cones frees forest allowed ret weight
    · intro C F cones frees forest allowed ret
      rw [←factored_layer_evaluator_bridge]
      exact h.count cones frees forest allowed ret
  · intro h
    constructor
    · intro C F profile bits
      rw [←factored_layer_column_bridge]
      exact h.column profile bits
    · intro C F V vertices frees profiles weight
      rw [factored_layer_kernel_bridge]
      exact h.configurations vertices frees profiles weight
    · intro C F cones frees plan weight
      rw [factored_layer_prefix_bridge]
      exact h.prefixGraphs cones frees plan weight
    · intro C F cones frees plan weight
      rw [factored_layer_row_prefix_bridge,factored_layer_prefix_bridge]
      exact h.sourceRows cones frees plan weight
    · intro C F cones frees forest allowed ret weight portals
      rw [factored_layer_whole_bridge]
      exact h.whole cones frees forest allowed ret weight portals
    · exact h.invalid
    · intro C F cones frees forest allowed ret weight
      rw [factored_layer_evaluator_bridge]
      exact h.evaluator cones frees forest allowed ret weight
    · intro C F cones frees forest allowed ret
      rw [factored_layer_evaluator_bridge]
      exact h.count cones frees forest allowed ret

theorem factored_layer_package : FactoredLayerSpecification.{u,v,w} :=
  factored_layer_specification_iff.mpr layer_sieve_package

end ReducibleFlow.Statement
