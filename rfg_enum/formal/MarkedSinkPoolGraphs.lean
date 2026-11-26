module
public import ReachableSinkRestrictions
public import PoolHeaderGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v}

abbrev MarkedSinkPoolHeaderGraph (P : Type p) (owner : V → C) (marked : C → Prop) :=
  MarkedSinkHeaderGraph owner marked × (P → C → Prop)

def forgetMarkedSinkPoolGraph {P : Type p} {owner : V → C} {marked : C → Prop}
    (graph : MarkedSinkPoolHeaderGraph P owner marked) : PoolHeaderGraph P owner :=
  (graph.fst.val, graph.snd)

abbrev ReachableMarkedSinkPoolHeaderGraph (P : Type p) (owner : V → C) (marked : C → Prop) :=
  {graph : MarkedSinkPoolHeaderGraph P owner marked // ∀ head, PoolHeaderReached (forgetMarkedSinkPoolGraph graph) head}

abbrev ExactMarkedSinkPoolHeaderGraph (P : Type p) (owner : V → C) (marked required : C → Prop) :=
  {graph : MarkedSinkPoolHeaderGraph P owner marked //
    ∀ head, PoolHeaderReached (forgetMarkedSinkPoolGraph graph) head ↔ required head}

noncomputable def markedSinkPoolHeaderGraphListing {P : Type p} (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) (marked : C → Prop) :
    FiniteListing (MarkedSinkPoolHeaderGraph P owner marked) :=
  productListing (markedSinkHeaderGraphListing tails heads owner marked) (headerCrossListing pools heads)

noncomputable def reachableMarkedSinkPoolHeaderGraphListing {P : Type p} (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) (marked : C → Prop) :
    FiniteListing (ReachableMarkedSinkPoolHeaderGraph P owner marked) :=
  subtypeListing (markedSinkPoolHeaderGraphListing pools tails heads owner marked) _

noncomputable def exactMarkedSinkPoolHeaderGraphListing {P : Type p} (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) (marked required : C → Prop) :
    FiniteListing (ExactMarkedSinkPoolHeaderGraph P owner marked required) :=
  subtypeListing (markedSinkPoolHeaderGraphListing pools tails heads owner marked) _

theorem marked_sink_pool_header_graph_count {P : Type p} (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (marked : C → Prop) :
    finiteCardinality ⟨markedSinkPoolHeaderGraphListing pools tails heads owner marked⟩ =
      finiteCardinality ⟨markedSinkHeaderGraphListing tails heads owner marked⟩ *
        2 ^ (pools.elements.length * heads.elements.length) := by
  rw [cardinality_product ⟨markedSinkHeaderGraphListing tails heads owner marked⟩ ⟨headerCrossListing pools heads⟩,
    header_cross_predicate_count pools heads]

end ReducibleFlow.Formal

