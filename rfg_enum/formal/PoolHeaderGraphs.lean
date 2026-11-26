module
public import HeaderReachableLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v}

abbrev PoolHeaderGraph (P : Type p) (owner : V → C) := AcyclicHeaderGraph owner × (P → C → Prop)

def PoolHeaderReached {P : Type p} {owner : V → C} (graph : PoolHeaderGraph P owner) (head : C) : Prop :=
  PoolReached (headerCondensation owner graph.fst.val) graph.snd head

abbrev ReachablePoolHeaderGraph (P : Type p) (owner : V → C) :=
  {graph : PoolHeaderGraph P owner // ∀ head, PoolHeaderReached graph head}

abbrev ExactPoolHeaderGraph (P : Type p) (owner : V → C) (required : C → Prop) :=
  {graph : PoolHeaderGraph P owner // ∀ head, PoolHeaderReached graph head ↔ required head}

noncomputable def poolHeaderGraphListing {P : Type p} (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) : FiniteListing (PoolHeaderGraph P owner) :=
  productListing (acyclicHeaderGraphListing tails heads owner) (headerCrossListing pools heads)

noncomputable def reachablePoolHeaderGraphListing {P : Type p} (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) :
    FiniteListing (ReachablePoolHeaderGraph P owner) := subtypeListing (poolHeaderGraphListing pools tails heads owner) _

noncomputable def exactPoolHeaderGraphListing {P : Type p} (pools : FiniteListing P)
    (tails : FiniteListing V) (heads : FiniteListing C) (owner : V → C) (required : C → Prop) :
    FiniteListing (ExactPoolHeaderGraph P owner required) := subtypeListing (poolHeaderGraphListing pools tails heads owner) _

theorem pool_header_graph_count {P : Type p} (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) :
    finiteCardinality ⟨poolHeaderGraphListing pools tails heads owner⟩ =
      finiteCardinality ⟨acyclicHeaderGraphListing tails heads owner⟩ *
        2 ^ (pools.elements.length * heads.elements.length) := by
  rw [cardinality_product ⟨acyclicHeaderGraphListing tails heads owner⟩ ⟨headerCrossListing pools heads⟩,
    header_cross_predicate_count pools heads]

theorem pool_header_reached_step {P : Type p} {owner : V → C} (graph : PoolHeaderGraph P owner)
    {first second : C} (before : PoolHeaderReached graph first)
    (edge : headerCondensation owner graph.fst.val first second) : PoolHeaderReached graph second :=
  pool_reached_step before edge

theorem pool_header_reached_feed {P : Type p} {owner : V → C} (graph : PoolHeaderGraph P owner)
    (pool : P) (head : C) (feed : graph.snd pool head) : PoolHeaderReached graph head :=
  pool_reached_feed feed

end ReducibleFlow.Formal

