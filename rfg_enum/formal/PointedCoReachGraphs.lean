module
public import CoReachHeaderLayers

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u v p
variable {V : Type u} {C : Type v} {P : Type p}

abbrev CoReachPointedPoolHeaderGraph (P : Type p) (owner : V → C) (exit : C) :=
  {graph : ReachablePoolHeaderGraph P owner // ∀ head, Reach (headerCondensation owner graph.val.fst.val) head exit}

abbrev ExactCoReachPointedPoolHeaderGraph (P : Type p) (owner : V → C) (exit : C) (required : C → Prop) :=
  {graph : ReachablePoolHeaderGraph P owner // ∀ head, Reach (headerCondensation owner graph.val.fst.val) head exit ↔ required head}

noncomputable def coReachPointedPoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (exit : C) : FiniteListing (CoReachPointedPoolHeaderGraph P owner exit) :=
  subtypeListing (reachablePoolHeaderGraphListing pools tails heads owner) _

noncomputable def exactCoReachPointedPoolHeaderGraphListing (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (exit : C) (required : C → Prop) :
    FiniteListing (ExactCoReachPointedPoolHeaderGraph P owner exit required) :=
  subtypeListing (reachablePoolHeaderGraphListing pools tails heads owner) _

theorem exact_pointed_pool_exit_inside {owner : V → C} {exit : C} {required : C → Prop}
    (graph : ExactCoReachPointedPoolHeaderGraph P owner exit required) : required exit :=
  (graph.property exit).mp Reach.refl

theorem exact_pointed_pool_no_incoming {owner : V → C} {exit : C} {required : C → Prop}
    (graph : ExactCoReachPointedPoolHeaderGraph P owner exit required) (tail : V) (head : C)
    (outside : ¬ required (owner tail)) (member : required head) : ¬ graph.val.val.fst.val tail head := by
  intro edge
  exact outside ((graph.property (owner tail)).mp
    (reach_trans (reach_edge ⟨tail, rfl, edge⟩) ((graph.property head).mpr member)))

theorem header_co_reaches_singleton_iff (owner : V → C) (edges : V → C → Prop) (exit head : C) :
    HeaderCoReaches owner edges (fun chosen => chosen = exit) head ↔ Reach (headerCondensation owner edges) head exit := by
  constructor
  · intro ⟨target, same, path⟩
    exact same ▸ path
  · intro path
    exact ⟨exit, rfl, path⟩

abbrev PointedPoolCoReachedMarks (P : Type p) (owner : V → C) (exit : C) :=
  Sigma (fun required : C → Prop => ExactCoReachPointedPoolHeaderGraph P owner exit required)

def pointedPoolGraphToCoReachedMarks {owner : V → C} (exit : C) (graph : ReachablePoolHeaderGraph P owner) :
    PointedPoolCoReachedMarks P owner exit :=
  ⟨fun head => Reach (headerCondensation owner graph.val.fst.val) head exit, ⟨graph, fun _ => Iff.rfl⟩⟩

def coReachedMarksToPointedPoolGraph {owner : V → C} {exit : C} (data : PointedPoolCoReachedMarks P owner exit) :
    ReachablePoolHeaderGraph P owner := data.snd.val

theorem pointed_pool_graph_co_reached_marks_roundtrip {owner : V → C} (exit : C)
    (graph : ReachablePoolHeaderGraph P owner) :
    coReachedMarksToPointedPoolGraph (pointedPoolGraphToCoReachedMarks exit graph) = graph := rfl

theorem co_reached_marks_pointed_pool_graph_roundtrip {owner : V → C} {exit : C}
    (data : PointedPoolCoReachedMarks P owner exit) :
    pointedPoolGraphToCoReachedMarks exit (coReachedMarksToPointedPoolGraph data) = data := by
  rcases data with ⟨required, graph, exactCo⟩
  have same : (fun head => Reach (headerCondensation owner graph.val.fst.val) head exit) = required :=
    funext (fun head => propext (exactCo head))
  cases same
  rfl

theorem pointed_pool_graph_exact_co_reached_mark_sum (pools : FiniteListing P) (tails : FiniteListing V)
    (heads : FiniteListing C) (owner : V → C) (exit : C) :
    finiteCardinality ⟨reachablePoolHeaderGraphListing pools tails heads owner⟩ =
      ((predicateListing heads.elements heads.complete).elements.map (fun required =>
        finiteCardinality ⟨exactCoReachPointedPoolHeaderGraphListing pools tails heads owner exit required⟩)).sum := by
  let marks := predicateListing heads.elements heads.complete
  let data := sigmaListing marks (exactCoReachPointedPoolHeaderGraphListing pools tails heads owner exit)
  have counted := cardinality_bijection ⟨reachablePoolHeaderGraphListing pools tails heads owner⟩ ⟨data⟩
    (pointedPoolGraphToCoReachedMarks exit) coReachedMarksToPointedPoolGraph
    (pointed_pool_graph_co_reached_marks_roundtrip exit) co_reached_marks_pointed_pool_graph_roundtrip
  exact counted.trans (cardinality_sigma marks
    (fun required => ⟨exactCoReachPointedPoolHeaderGraphListing pools tails heads owner exit required⟩) ⟨data⟩)

end ReducibleFlow.Formal

