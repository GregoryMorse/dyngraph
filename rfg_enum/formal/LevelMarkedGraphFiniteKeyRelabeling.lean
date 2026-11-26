module
public import LevelMarkedGraphRelabelKeys

@[expose] public section

/-! Complete finite graph keys follow the genuine full family relabeling.
Equal dimensions/budgets are DERIVED, and every lifted getter is preserved. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def levelMarkedGraphRelabelKeyLabels (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (children : V → Prop) (nextChildren : W → Prop)
    (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex) :
    LabelIso (LevelFiniteRefinedKey (source.elements.length - 1) (selectionSize source.elements children))
      (LevelFiniteRefinedKey (target.elements.length - 1) (selectionSize target.elements nextChildren)) :=
  levelFiniteRefinedKeyResizeLabels
    (congrArg (fun size => size - 1) (bijection_listing_length source target labels.forward labels.backward labels.left_inverse labels.right_inverse))
    (selection_size_marked_relabel source target labels children nextChildren childLabels)

theorem level_marked_graph_key_relabel_entry (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (children : V → Prop) (nextChildren : W → Prop)
    (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex)
    (key : LevelFiniteRefinedKey (source.elements.length - 1) (selectionSize source.elements children)) :
    levelFiniteRefinedEntry ((levelMarkedGraphRelabelKeyLabels source target labels children nextChildren childLabels).forward key) =
      levelFiniteRefinedEntry key := level_finite_refined_key_resize_entry _ _ key

theorem level_marked_graph_key_relabel_histogram (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (children : V → Prop) (nextChildren : W → Prop)
    (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex)
    (key : LevelFiniteRefinedKey (source.elements.length - 1) (selectionSize source.elements children)) (tag : Nat × Bool) :
    levelFiniteRefinedHistogram ((levelMarkedGraphRelabelKeyLabels source target labels children nextChildren childLabels).forward key) tag =
      levelFiniteRefinedHistogram key tag := level_finite_refined_key_resize_histogram _ _ key tag

theorem level_marked_graph_key_relabel_return (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (children : V → Prop) (nextChildren : W → Prop)
    (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex)
    (key : LevelFiniteRefinedKey (source.elements.length - 1) (selectionSize source.elements children)) :
    levelFiniteRefinedReturn ((levelMarkedGraphRelabelKeyLabels source target labels children nextChildren childLabels).forward key) =
      levelFiniteRefinedReturn key := level_finite_refined_key_resize_return _ _ key

theorem level_marked_graph_actual_key_relabel (source : FiniteListing V) (target : FiniteListing W)
    (labels : LabelIso V W) (h : V) (j : W) (seeds : V → Prop) (nextSeeds : W → Prop) (ret : Option V) (nextReturn : Option W)
    (roots : labels.forward h = j) (marked : ∀ vertex, nextSeeds (labels.forward vertex) ↔ seeds vertex)
    (returns : ret.map labels.forward = nextReturn) (children : V → Prop) (nextChildren : W → Prop)
    (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex) (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelActualFiniteRefinedKey target j nextChildren nextReturn
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).val
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).property.loopless =
      (levelMarkedGraphRelabelKeyLabels source target labels children nextChildren childLabels).forward
        (levelActualFiniteRefinedKey source h children ret graph.val graph.property.loopless) := by
  apply level_finite_refined_key_lift_injective
  · rw [level_actual_finite_refined_entry, level_marked_graph_key_relabel_entry, level_actual_finite_refined_entry]
    exact level_marked_graph_relabel_entry_key source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph
  · intro tag
    rw [level_actual_finite_refined_histogram, level_marked_graph_key_relabel_histogram, level_actual_finite_refined_histogram]
    exact level_marked_graph_relabel_child_histogram source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph
      children nextChildren childLabels tag
  · rw [level_actual_finite_refined_return, level_marked_graph_key_relabel_return, level_actual_finite_refined_return]
    exact level_marked_graph_relabel_return_key source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph

end ReducibleFlow.Formal

