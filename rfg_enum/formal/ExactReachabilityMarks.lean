module
public import PoolHeaderRelabeling

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v} {P : Type p}

abbrev PoolGraphReachedMarks (P : Type p) (owner : V → C) :=
  Sigma (fun marked : C → Prop => ExactPoolHeaderGraph P owner marked)

def poolGraphToReachedMarks {owner : V → C} (graph : PoolHeaderGraph P owner) : PoolGraphReachedMarks P owner :=
  ⟨PoolHeaderReached graph, ⟨graph, fun _ => Iff.rfl⟩⟩

def reachedMarksToPoolGraph {owner : V → C} (data : PoolGraphReachedMarks P owner) : PoolHeaderGraph P owner :=
  data.snd.val

theorem pool_graph_reached_marks_roundtrip {owner : V → C} (graph : PoolHeaderGraph P owner) :
    reachedMarksToPoolGraph (poolGraphToReachedMarks graph) = graph := rfl

theorem reached_marks_pool_graph_roundtrip {owner : V → C} (data : PoolGraphReachedMarks P owner) :
    poolGraphToReachedMarks (reachedMarksToPoolGraph data) = data := by
  rcases data with ⟨marked, graph, property⟩
  have same : PoolHeaderReached graph = marked := funext (fun head => propext (property head))
  cases same
  rfl

def poolGraphReachedMarksLabels (P : Type p) (owner : V → C) :
    LabelIso (PoolHeaderGraph P owner) (PoolGraphReachedMarks P owner) where
  forward := poolGraphToReachedMarks
  backward := reachedMarksToPoolGraph
  left_inverse := pool_graph_reached_marks_roundtrip
  right_inverse := reached_marks_pool_graph_roundtrip

theorem pool_graph_exact_reached_mark_sum (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) :
    finiteCardinality ⟨poolHeaderGraphListing pools tails heads owner⟩ =
      ((predicateListing heads.elements heads.complete).elements.map (fun marked =>
        finiteCardinality ⟨exactPoolHeaderGraphListing pools tails heads owner marked⟩)).sum := by
  let marks := predicateListing heads.elements heads.complete
  let data := sigmaListing marks (exactPoolHeaderGraphListing pools tails heads owner)
  have counted := cardinality_bijection ⟨poolHeaderGraphListing pools tails heads owner⟩ ⟨data⟩
    poolGraphToReachedMarks reachedMarksToPoolGraph pool_graph_reached_marks_roundtrip reached_marks_pool_graph_roundtrip
  exact counted.trans (cardinality_sigma marks (fun marked => ⟨exactPoolHeaderGraphListing pools tails heads owner marked⟩) ⟨data⟩)

end ReducibleFlow.Formal

