module
public import LayerPrefixGraph
public import LayerEnabledRegimeSieve
public import FiniteLabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u w
variable {C : Type u} {F : Type w}

open Classical

def layerPrefixSourceLabel (plan : LayerPrefixPlan C F) :
    Option (LayerPlacedNode plan) → Option (Sum C F)
  | none => none
  | some source => some source.val

theorem layer_prefix_source_label_injective (plan : LayerPrefixPlan C F) :
    Function.Injective (layerPrefixSourceLabel plan) := by
  intro first second same
  cases first with
  | none => cases second <;> cases same <;> rfl
  | some first =>
    cases second with
    | none => cases same
    | some second =>
      apply congrArg some
      apply Subtype.ext
      exact Option.some.inj same

theorem layer_prefix_incoming_correspondence (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan))
    (source : Option (LayerPlacedNode plan)) (target : LayerPlacedNode plan) :
    layerPrefixGraphFromOptional plan data source (some target) ↔
      layerOptionalIncoming (layerPrefixProfile plan) data.val (layerPrefixSourceLabel plan source) target := by
  cases source with
  | none => rfl
  | some source =>
    rcases source with ⟨node, active⟩
    cases node <;> rfl

theorem layer_prefix_optional_incoming_active (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan))
    (source : Sum C F) (target : LayerPlacedNode plan)
    (edge : layerOptionalIncoming (layerPrefixProfile plan) data.val (some source) target) :
    0 < plan.position source := by
  cases source with
  | inl c => exact (layer_prefix_forced_earlier plan target c edge).1
  | inr f => exact (data.property f target edge).1

def LayerPrefixOnlyRoot (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∀ source, E source (some target) ↔ source = none

def LayerPrefixHasPrevious (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ source : LayerPlacedNode plan,
    plan.position source.val + 1 = plan.position target.val ∧ E (some source) (some target)

def LayerPrefixOnlyCone (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop)
    (target : LayerPlacedNode plan) : Prop :=
  ∃ c, ∃ active : 0 < plan.position (.inl c),
    E (some ⟨.inl c, active⟩) (some target) ∧
      ∀ source, E source (some target) → source = some ⟨.inl c, active⟩

/-- The literal first-layer, previous-layer, and single-cone exclusions
on an actual graph on the placed vertices and virtual root. -/
def LayerPrefixGraphGood (plan : LayerPrefixPlan C F)
    (E : Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) : Prop :=
  ∀ target, if plan.position target.val = 1 then LayerPrefixOnlyRoot plan E target else
    LayerPrefixHasPrevious plan E target ∧ ¬ LayerPrefixOnlyCone plan E target

theorem layer_prefix_only_root_correspondence (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (target : LayerPlacedNode plan) :
    LayerPrefixOnlyRoot plan (layerPrefixGraphFromOptional plan data) target ↔
      LayerOptionalOnlyRoot (layerPrefixProfile plan) data.val target := by
  constructor
  · intro only source
    cases source with
    | none => exact ⟨fun _ => rfl, fun _ => (only none).mpr rfl⟩
    | some source =>
      constructor
      · intro edge
        have active := layer_prefix_optional_incoming_active plan data source target edge
        have actual := (layer_prefix_incoming_correspondence plan data (some ⟨source, active⟩) target).mpr edge
        have impossible := (only (some ⟨source, active⟩)).mp actual
        cases impossible
      · intro impossible
        cases impossible
  · intro only source
    cases source with
    | none => exact ⟨fun _ => rfl, fun _ => (only none).mpr rfl⟩
    | some source =>
      constructor
      · intro edge
        have incoming := (layer_prefix_incoming_correspondence plan data (some source) target).mp edge
        have impossible := (only (some source.val)).mp incoming
        cases impossible
      · intro impossible
        cases impossible

theorem layer_prefix_previous_correspondence (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (target : LayerPlacedNode plan) :
    LayerPrefixHasPrevious plan (layerPrefixGraphFromOptional plan data) target ↔
      LayerOptionalHasPrevious (layerPrefixProfile plan) data.val target := by
  constructor
  · rintro ⟨⟨source, active⟩, previous, edge⟩
    cases source with
    | inl c => exact Or.inl ⟨c, ⟨active, previous⟩, edge⟩
    | inr f => exact Or.inr ⟨f, ⟨active, previous⟩, edge⟩
  · intro previous
    rcases previous with ⟨c, ⟨active, next⟩, edge⟩ | ⟨f, ⟨active, next⟩, edge⟩
    · exact ⟨⟨.inl c, active⟩, next, edge⟩
    · exact ⟨⟨.inr f, active⟩, next, edge⟩

theorem layer_prefix_only_cone_correspondence (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) (target : LayerPlacedNode plan) :
    LayerPrefixOnlyCone plan (layerPrefixGraphFromOptional plan data) target ↔
      LayerOptionalOnlyCone (layerPrefixProfile plan) data.val target := by
  constructor
  · rintro ⟨c, active, hit, only⟩
    refine ⟨c, hit, ?_⟩
    intro source edge
    cases source with
    | none =>
      have impossible := only none edge
      cases impossible
    | some source =>
      have placed := layer_prefix_optional_incoming_active plan data source target edge
      have actual := (layer_prefix_incoming_correspondence plan data (some ⟨source, placed⟩) target).mpr edge
      exact congrArg (layerPrefixSourceLabel plan) (only (some ⟨source, placed⟩) actual)
  · rintro ⟨c, hit, only⟩
    have active := layer_prefix_optional_incoming_active plan data (.inl c) target hit
    refine ⟨c, active, hit, ?_⟩
    intro source edge
    have incoming := (layer_prefix_incoming_correspondence plan data source target).mp edge
    exact layer_prefix_source_label_injective plan (only (layerPrefixSourceLabel plan source) incoming)

theorem layer_prefix_graph_good_correspondence (plan : LayerPrefixPlan C F)
    (data : LayerEligibleOptionalEdges (layerPrefixProfile plan)) :
    LayerPrefixGraphGood plan (layerPrefixGraphFromOptional plan data) ↔
      LayerOptionalEdgesGood (layerPrefixProfile plan) data.val := by
  have each : ∀ target,
      (if plan.position target.val = 1 then
        LayerPrefixOnlyRoot plan (layerPrefixGraphFromOptional plan data) target else
        LayerPrefixHasPrevious plan (layerPrefixGraphFromOptional plan data) target ∧
          ¬ LayerPrefixOnlyCone plan (layerPrefixGraphFromOptional plan data) target) ↔
      (if (layerPrefixProfile plan target).first then
        LayerOptionalOnlyRoot (layerPrefixProfile plan) data.val target else
        LayerOptionalHasPrevious (layerPrefixProfile plan) data.val target ∧
          ¬ LayerOptionalOnlyCone (layerPrefixProfile plan) data.val target) := by
    intro target
    by_cases first : plan.position target.val = 1
    · simp only [layerPrefixProfile, first, decide_true, if_true]
      exact layer_prefix_only_root_correspondence plan data target
    · simp only [layerPrefixProfile, first, decide_false, Bool.false_eq_true, if_false]
      exact and_congr (layer_prefix_previous_correspondence plan data target)
        (not_congr (layer_prefix_only_cone_correspondence plan data target))
  exact ⟨fun good target => (each target).mp (good target),
    fun good target => (each target).mpr (good target)⟩

noncomputable def layerGoodPrefixGraphListing (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) :
    FiniteListing {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} :=
  subtypeListing (layerPrefixGraphListing cones frees plan) _

noncomputable def layerGoodPrefixGraphLabels (plan : LayerPrefixPlan C F) :
    LabelIso {data : LayerEligibleOptionalEdges (layerPrefixProfile plan) //
        LayerOptionalEdgesGood (layerPrefixProfile plan) data.val}
      {graph : LayerPrefixGraphFamily plan // LayerPrefixGraphGood plan graph.val} :=
  markedSubtypeLabels (layerPrefixOptionalGraphLabels plan) _ _
    (fun data => layer_prefix_graph_good_correspondence plan data)

theorem layer_good_prefix_graph_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) :
    finiteCardinality ⟨layerGoodConfigurationListing (layerPlacedNodeListing cones frees plan) frees
      (layerPrefixProfile plan)⟩ = finiteCardinality ⟨layerGoodPrefixGraphListing cones frees plan⟩ := by
  rw [layer_good_optional_edge_count (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan)]
  let labels := layerGoodPrefixGraphLabels plan
  exact cardinality_bijection _ _ labels.forward labels.backward labels.left_inverse labels.right_inverse

/-- The signed transition sieve equals the cardinality of the independently
specified actual layered graph family, including its direct-set choices. -/
theorem layer_prefix_regime_sieve_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) :
    ((layerRegimeAssignmentListing (layerPlacedNodeListing cones frees plan)).elements.map (fun regimes =>
      layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes *
        (finiteCardinality ⟨layerRegimeConfigurationListing (layerPlacedNodeListing cones frees plan)
          frees (layerPrefixProfile plan) regimes⟩ : Int))).sum =
      (finiteCardinality ⟨layerGoodPrefixGraphListing cones frees plan⟩ : Int) := by
  rw [layer_regime_configuration_count (layerPlacedNodeListing cones frees plan) frees (layerPrefixProfile plan),
    layer_good_prefix_graph_count cones frees plan]

theorem layer_good_prefix_graph_weighted_sum (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) :
    ((layerGoodConfigurationListing (layerPlacedNodeListing cones frees plan) frees
      (layerPrefixProfile plan)).elements.map (fun config => weight (layerPrefixGraphFromOptional plan
        ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config.val)))).sum =
      ((layerGoodPrefixGraphListing cones frees plan).elements.map (fun graph => weight graph.val.val)).sum := by
  let labels := (layerGoodOptionalEdgeLabels (layerPrefixProfile plan)).trans (layerGoodPrefixGraphLabels plan)
  exact weighted_sum_relabel_integer _ _ labels _ _ (fun _ => rfl)

theorem layer_prefix_enabled_regime_sieve_count (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F) :
    ((layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan)
      (layerPrefixProfile plan)).elements.map (fun regimes =>
      layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val *
        (finiteCardinality ⟨layerRegimeConfigurationListing (layerPlacedNodeListing cones frees plan)
          frees (layerPrefixProfile plan) regimes.val⟩ : Int))).sum =
      (finiteCardinality ⟨layerGoodPrefixGraphListing cones frees plan⟩ : Int) := by
  rw [layer_enabled_regime_configuration_count (layerPlacedNodeListing cones frees plan) frees
    (layerPrefixProfile plan), layer_good_prefix_graph_count cones frees plan]

/-- Exact identity for every graph weight, hence separately for every
direct, return, or degree key retained by the transition evaluator. -/
theorem layer_prefix_enabled_regime_weighted_sieve (cones : FiniteListing C) (frees : FiniteListing F)
    (plan : LayerPrefixPlan C F)
    (weight : (Option (LayerPlacedNode plan) → Option (LayerPlacedNode plan) → Prop) → Int) :
    ((layerEnabledRegimeAssignmentListing (layerPlacedNodeListing cones frees plan)
      (layerPrefixProfile plan)).elements.map (fun regimes =>
      layerRegimeAssignmentSign (layerPlacedNodeListing cones frees plan) regimes.val *
        ((layerRegimeConfigurationListing (layerPlacedNodeListing cones frees plan)
          frees (layerPrefixProfile plan) regimes.val).elements.map (fun config =>
          weight (layerPrefixGraphFromOptional plan
            ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config.val)))).sum)).sum =
      ((layerGoodPrefixGraphListing cones frees plan).elements.map (fun graph => weight graph.val.val)).sum := by
  exact (layer_enabled_regime_weighted_sieve (layerPlacedNodeListing cones frees plan) frees
    (layerPrefixProfile plan) (fun config => weight (layerPrefixGraphFromOptional plan
      ((layerIncomingOptionalEdgeLabels (layerPrefixProfile plan)).forward config)))).trans
        (layer_good_prefix_graph_weighted_sum cones frees plan weight)

end ReducibleFlow.Formal

