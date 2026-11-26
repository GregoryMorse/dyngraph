module
public import SelfcoreLiteralNativeReverseChildTaggedIso

@[expose] public section

namespace ReducibleFlow.Formal
open Classical
public theorem portPrivate_SelfcoreLiteralNativeReverseStateEquality_returnGraphEquality {C : Type} (point : C)
    (first second : SelfcoreTowerReturnGraph C point) (same : first.graph.val=second.graph.val) : first=second := by
  cases first with
  | mk fg fs fr =>
    cases second with
    | mk sg ss sr =>
      have graphs : fg=sg := Subtype.ext same
      cases graphs
      rfl

section
variable {C : Type} (level : SelfcoreLiteralMLevel) (remaining : List SelfcoreLiteralMLevel)
  (vertices : FiniteListing C) (point mark : C)
  (firstReturn secondReturn : SelfcoreTowerReturnGraph C point)
  (firstAssignment : {a : C // firstReturn.graph.val (some a) none} → Fin (remaining.length+2))
  (secondAssignment : {a : C // secondReturn.graph.val (some a) none} → Fin (remaining.length+2))
  (first : selfcoreLiteralNativeChainChoice level remaining
    (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment))
  (second : selfcoreLiteralNativeChainChoice level remaining
    (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment))
  (iso : SelfcoreNativeChainStateIso
    (selfcoreLiteralNativeChainAdvance level remaining (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment) first)
    (selfcoreLiteralNativeChainAdvance level remaining (selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment) second))
  (physical : ∀ a : Option (SelfcoreLiteralNativeStepBody level
      (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment)),iso.graph.forward a=a)

include physical in
theorem selfcore_literal_native_M_reverse_actual_input_state_AND_literal_choice_equal :
    selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment=
      selfcorePhysicalChildTaggedState vertices point mark secondReturn secondAssignment ∧ HEq first second := by
  have relation := selfcore_literal_native_M_reverse_child_WHOLE_original_return_relation level remaining vertices point mark
    firstReturn secondReturn firstAssignment secondAssignment first second iso physical
  have graphs := portPrivate_SelfcoreLiteralNativeReverseStateEquality_returnGraphEquality point firstReturn secondReturn relation
  have tags := selfcore_literal_native_M_reverse_child_ALL_original_minimum_tags level remaining vertices point mark
    firstReturn secondReturn firstAssignment secondAssignment first second iso physical
  cases graphs
  have assignments : firstAssignment=secondAssignment := by
    funext a
    exact tags a a rfl
  cases assignments
  refine ⟨rfl,?_⟩
  exact heq_of_eq (selfcore_literal_native_M_step_tagged_physical_iso_recovers_entire_choice level remaining
    (selfcorePhysicalChildTaggedState vertices point mark firstReturn firstAssignment) first second iso physical)

end
end ReducibleFlow.Formal

