module
public import LevelMarkedFlatGraphRelabeling

@[expose] public section

/-! The full ORIGINAL graph-family maps preserve entry/shot, EVERY
child-histogram tag and literal full return in-degree. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}
variable (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
  (h : V) (j : W) (seeds : V → Prop) (nextSeeds : W → Prop) (ret : Option V) (nextReturn : Option W)
  (roots : labels.forward h = j) (marked : ∀ vertex, nextSeeds (labels.forward vertex) ↔ seeds vertex)
  (returns : ret.map labels.forward = nextReturn)

theorem level_marked_graph_relabel_entry_key (graph : LevelMarkedFlatGraph V h seeds ret) :
    (bipartiteOutDegree target
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).val j,
      levelActualReturnShot
        (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).val nextReturn j) =
      (bipartiteOutDegree source graph.val h, levelActualReturnShot graph.val ret h) := by
  have degrees := level_actual_full_degree_iso source target (transportedRelationIso labels graph.val) h
  change bipartiteOutDegree target (transportedRelation labels graph.val) (labels.forward h) = bipartiteOutDegree source graph.val h at degrees
  rw [roots] at degrees
  have shots := level_actual_return_shot_iso (transportedRelationIso labels graph.val) ret h
  change levelActualReturnShot (transportedRelation labels graph.val) (ret.map labels.forward) (labels.forward h) =
    levelActualReturnShot graph.val ret h at shots
  rw [roots, returns] at shots
  exact Prod.ext degrees shots

theorem level_marked_graph_relabel_return_key (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelActualReturnInDegree target
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).val nextReturn =
      levelActualReturnInDegree source graph.val ret := by
  have counted := level_actual_return_indegree_iso source target (transportedRelationIso labels graph.val) ret
  change levelActualReturnInDegree target (transportedRelation labels graph.val) (ret.map labels.forward) =
    levelActualReturnInDegree source graph.val ret at counted
  rw [returns] at counted
  exact counted

theorem level_marked_graph_relabel_child_histogram (graph : LevelMarkedFlatGraph V h seeds ret)
    (children : V → Prop) (nextChildren : W → Prop)
    (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex) (tag : Nat × Bool) :
    levelActualChildKeyHistogram target
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).val nextReturn nextChildren tag =
      levelActualChildKeyHistogram source graph.val ret children tag := by
  have counted := level_actual_child_histogram_iso source target (transportedRelationIso labels graph.val) ret children nextChildren childLabels tag
  change levelActualChildKeyHistogram target (transportedRelation labels graph.val) (ret.map labels.forward) nextChildren tag =
    levelActualChildKeyHistogram source graph.val ret children tag at counted
  rw [returns] at counted
  exact counted

theorem level_marked_graph_relabel_key_selection (graph : LevelMarkedFlatGraph V h seeds ret)
    (children : V → Prop) (nextChildren : W → Prop)
    (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex)
    (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    levelActualRefinedKeySelection target j nextChildren nextReturn entryKey childHistogram returnIn
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).val ↔
      levelActualRefinedKeySelection source h children ret entryKey childHistogram returnIn graph.val := by
  simp only [levelActualRefinedKeySelection, level_marked_graph_relabel_entry_key source target labels h j seeds nextSeeds ret nextReturn roots marked returns,
    level_marked_graph_relabel_child_histogram source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph children nextChildren childLabels,
    level_marked_graph_relabel_return_key source target labels h j seeds nextSeeds ret nextReturn roots marked returns]

end ReducibleFlow.Formal

