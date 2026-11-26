module
public import PairedEndpointGraphAction

@[expose] public section

/-! BOTH full inverse maps from actual action-fixed marked graphs to the
ORIGINAL distinct-endpoint fixed family used in the complete class formula. -/
namespace ReducibleFlow.Formal
universe u
variable {V : Type u}

theorem double_pointed_endpoint_fixed_graph_ext {permutation : LabelIso V V} {loops : Bool}
    (first second : DoublePointedEndpointFixedGraph permutation loops)
    (entry : first.fst.fst.val = second.fst.fst.val)
    (exit : first.fst.snd.val.val = second.fst.snd.val.val)
    (edges : first.snd.val.val.val = second.snd.val.val.val) : first = second := by
  obtain ⟨⟨⟨a, fixedA⟩, ⟨⟨b, fixedB⟩, apart⟩⟩, ⟨⟨⟨E, loopE⟩, invariantE⟩, reachE⟩⟩ := first
  obtain ⟨⟨⟨c, fixedC⟩, ⟨⟨d, fixedD⟩, away⟩⟩, ⟨⟨⟨F, loopF⟩, invariantF⟩, reachF⟩⟩ := second
  change a = c at entry
  change b = d at exit
  change E = F at edges
  subst c
  subst d
  subst F
  rfl

def pairedEndpointFixedGraphLabels (permutation : LabelIso V V) (loops : Bool) :
    LabelIso {graph : PairedEndpointGraph V loops // (pairedEndpointGraphAction V loops).act permutation graph = graph}
      (DoublePointedEndpointFixedGraph permutation loops) where
  forward graph :=
    ⟨⟨⟨graph.val.fst.val.fst, ((paired_endpoint_action_fixed_iff permutation loops graph.val).mp graph.property).1⟩,
      ⟨⟨graph.val.fst.val.snd, ((paired_endpoint_action_fixed_iff permutation loops graph.val).mp graph.property).2.1⟩,
        fun same => graph.val.fst.property (congrArg Subtype.val same)⟩⟩,
      ⟨⟨⟨graph.val.snd.val, graph.val.snd.property.1⟩,
        ((paired_endpoint_action_fixed_iff permutation loops graph.val).mp graph.property).2.2⟩,
        graph.val.snd.property.2⟩⟩
  backward graph :=
    ⟨⟨⟨(graph.fst.fst.val, graph.fst.snd.val.val), fun same => graph.fst.snd.property (Subtype.ext same)⟩,
        ⟨graph.snd.val.val.val, graph.snd.val.val.property, graph.snd.property⟩⟩,
      (paired_endpoint_action_fixed_iff permutation loops _).mpr
        ⟨graph.fst.fst.property, graph.fst.snd.val.property, graph.snd.val.property⟩⟩
  left_inverse _ := Subtype.ext (paired_endpoint_graph_ext _ _ rfl rfl)
  right_inverse _ := double_pointed_endpoint_fixed_graph_ext _ _ rfl rfl rfl

theorem paired_endpoint_whole_action_fixed_count (vertices : FiniteListing V) (permutation : LabelIso V V) (loops : Bool) :
    (groupActionFixedPointListing (pairedEndpointGraphAction V loops) (pairedEndpointGraphListing vertices loops) permutation).elements.length =
      finiteCardinality ⟨doublePointedEndpointFixedGraphListing vertices permutation loops⟩ := by
  rw [cardinality_from_listing _ (doublePointedEndpointFixedGraphListing vertices permutation loops)]
  exact bijection_listing_length _ _ (pairedEndpointFixedGraphLabels permutation loops).forward
    (pairedEndpointFixedGraphLabels permutation loops).backward (pairedEndpointFixedGraphLabels permutation loops).left_inverse
    (pairedEndpointFixedGraphLabels permutation loops).right_inverse

end ReducibleFlow.Formal

