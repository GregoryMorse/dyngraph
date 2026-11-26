module
public import LevelMarkedChildKeyHistograms

@[expose] public section

/-! The complete child-key convolution holds on every original graph's
canonical decomposition, retaining all original child labels. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}

open Classical

variable (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret)

local notation "decoration" => levelMarkedGraphDecoration listing graph

theorem level_marked_graph_child_key_histogram (children : V → Prop)
    (childIsSeed : ∀ v, children v → seeds v) (tag : Nat × Bool) :
    levelActualChildKeyHistogram listing graph.val ret children tag =
    ((levelPartialRootListing listing (decoration).fst).elements.map (fun c =>
      levelConeInteriorChildKeyHistogram listing (decoration).fst (decoration).snd.val ret children c tag +
        bitValue (decide (children c.val ∧ levelConeChildRootKey listing (decoration).fst (decoration).snd.val ret c = tag)))).sum := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_child_key_histogram_convolution listing (decoration).fst (decoration).snd.val seeds ret
    (decoration).snd.property children childIsSeed tag

end ReducibleFlow.Formal

