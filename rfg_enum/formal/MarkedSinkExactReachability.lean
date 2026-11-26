module
public import MarkedSinkPoolRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v} {P : Type p}

abbrev MarkedSinkPoolReachedMarks (P : Type p) (owner : V → C) (marked : C → Prop) :=
  Sigma (fun required : C → Prop => ExactMarkedSinkPoolHeaderGraph P owner marked required)

def markedSinkPoolToReachedMarks {owner : V → C} {marked : C → Prop}
    (graph : MarkedSinkPoolHeaderGraph P owner marked) : MarkedSinkPoolReachedMarks P owner marked :=
  ⟨PoolHeaderReached (forgetMarkedSinkPoolGraph graph), ⟨graph, fun _ => Iff.rfl⟩⟩

def markedSinkReachedMarksToPool {owner : V → C} {marked : C → Prop}
    (data : MarkedSinkPoolReachedMarks P owner marked) : MarkedSinkPoolHeaderGraph P owner marked :=
  data.snd.val

theorem marked_sink_pool_reached_marks_roundtrip {owner : V → C} {marked : C → Prop}
    (graph : MarkedSinkPoolHeaderGraph P owner marked) :
    markedSinkReachedMarksToPool (markedSinkPoolToReachedMarks graph) = graph := rfl

theorem marked_sink_reached_marks_pool_roundtrip {owner : V → C} {marked : C → Prop}
    (data : MarkedSinkPoolReachedMarks P owner marked) :
    markedSinkPoolToReachedMarks (markedSinkReachedMarksToPool data) = data := by
  rcases data with ⟨required, graph, property⟩
  have same : PoolHeaderReached (forgetMarkedSinkPoolGraph graph) = required :=
    funext (fun head => propext (property head))
  cases same
  rfl

theorem marked_sink_pool_exact_reached_sum (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (marked : C → Prop) :
    finiteCardinality ⟨markedSinkPoolHeaderGraphListing pools tails heads owner marked⟩ =
      ((predicateListing heads.elements heads.complete).elements.map (fun required =>
        finiteCardinality ⟨exactMarkedSinkPoolHeaderGraphListing pools tails heads owner marked required⟩)).sum := by
  let requirements := predicateListing heads.elements heads.complete
  let data := sigmaListing requirements (exactMarkedSinkPoolHeaderGraphListing pools tails heads owner marked)
  have counted := cardinality_bijection ⟨markedSinkPoolHeaderGraphListing pools tails heads owner marked⟩ ⟨data⟩
    markedSinkPoolToReachedMarks markedSinkReachedMarksToPool
    marked_sink_pool_reached_marks_roundtrip marked_sink_reached_marks_pool_roundtrip
  exact counted.trans (cardinality_sigma requirements
    (fun required => ⟨exactMarkedSinkPoolHeaderGraphListing pools tails heads owner marked required⟩) ⟨data⟩)

end ReducibleFlow.Formal

