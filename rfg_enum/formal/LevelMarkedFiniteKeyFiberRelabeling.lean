module
public import LevelMarkedGraphFiniteKeyRelabeling
public import AnchoredSubsetCounting

@[expose] public section

/-! Exact ORIGINAL recursive coefficient-fiber inverse maps and counts.
Empty/invalid fibers and arbitrary full histogram queries are retained. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}
variable (source : FiniteListing V) (target : FiniteListing W) (labels : LabelIso V W)
  (h : V) (j : W) (seeds : V → Prop) (nextSeeds : W → Prop) (ret : Option V) (nextReturn : Option W)
  (roots : labels.forward h = j) (marked : ∀ vertex, nextSeeds (labels.forward vertex) ↔ seeds vertex)
  (returns : ret.map labels.forward = nextReturn) (children : V → Prop) (nextChildren : W → Prop)
  (childLabels : ∀ vertex, nextChildren (labels.forward vertex) ↔ children vertex)

noncomputable def levelMarkedFiniteKeyRelabelFiberLabels
    (key : LevelFiniteRefinedKey (source.elements.length - 1) (selectionSize source.elements children)) :
    LabelIso (LevelMarkedFiniteKeyFiber source h seeds children ret key)
      (LevelMarkedFiniteKeyFiber target j nextSeeds nextChildren nextReturn
        ((levelMarkedGraphRelabelKeyLabels source target labels children nextChildren childLabels).forward key)) := by
  let graphs := levelMarkedFlatGraphRelabelLabels source target labels h j seeds nextSeeds ret nextReturn roots marked returns
  let keys := levelMarkedGraphRelabelKeyLabels source target labels children nextChildren childLabels
  apply restrictedLabelIso graphs
  intro graph
  change levelActualFiniteRefinedKey source h children ret graph.val graph.property.loopless = key ↔
    levelActualFiniteRefinedKey target j nextChildren nextReturn
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).val
      (levelMarkedFlatGraphRelabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns graph).property.loopless = keys.forward key
  rw [level_marked_graph_actual_key_relabel source target labels h j seeds nextSeeds ret nextReturn roots marked returns
    children nextChildren childLabels graph]
  exact ⟨congrArg keys.forward, label_iso_injective keys⟩

include roots marked returns in
theorem level_marked_finite_key_fiber_count_relabel
    (key : LevelFiniteRefinedKey (source.elements.length - 1) (selectionSize source.elements children)) :
    finiteCardinality ⟨levelMarkedFiniteKeyFiberListing source h seeds children ret key⟩ =
      finiteCardinality ⟨levelMarkedFiniteKeyFiberListing target j nextSeeds nextChildren nextReturn
        ((levelMarkedGraphRelabelKeyLabels source target labels children nextChildren childLabels).forward key)⟩ := by
  let fibers := levelMarkedFiniteKeyRelabelFiberLabels source target labels h j seeds nextSeeds ret nextReturn roots marked returns
    children nextChildren childLabels key
  exact cardinality_bijection _ _ fibers.forward fibers.backward fibers.left_inverse fibers.right_inverse

include labels roots marked returns childLabels in
theorem level_marked_flat_selected_count_relabel (entryKey : Nat × Bool) (childHistogram : (Nat × Bool) → Nat) (returnIn : Nat) :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing source h seeds ret) (fun graph =>
      levelActualRefinedKeySelection source h children ret entryKey childHistogram returnIn graph.val)⟩ =
      finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing target j nextSeeds nextReturn) (fun graph =>
        levelActualRefinedKeySelection target j nextChildren nextReturn entryKey childHistogram returnIn graph.val)⟩ := by
  let graphs := levelMarkedFlatGraphRelabelLabels source target labels h j seeds nextSeeds ret nextReturn roots marked returns
  let selected := restrictedLabelIso graphs
    (fun graph => levelActualRefinedKeySelection source h children ret entryKey childHistogram returnIn graph.val)
    (fun graph => levelActualRefinedKeySelection target j nextChildren nextReturn entryKey childHistogram returnIn graph.val)
    (fun graph => (level_marked_graph_relabel_key_selection source target labels h j seeds nextSeeds ret nextReturn roots marked returns
      graph children nextChildren childLabels entryKey childHistogram returnIn).symm)
  exact cardinality_bijection _ _ selected.forward selected.backward selected.left_inverse selected.right_inverse

end ReducibleFlow.Formal

