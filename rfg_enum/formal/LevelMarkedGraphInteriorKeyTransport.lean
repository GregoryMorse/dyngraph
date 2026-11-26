module
public import LevelMarkedInteriorDegreeKeys

@[expose] public section

/-! Interior child keys of every original marked graph equal the keys
of its actual recursive cone contents with the exact local return. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}

variable (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret)

local notation "decoration" => levelMarkedGraphDecoration listing graph

theorem level_marked_graph_interior_refined_key (c : LevelPartialRoot (decoration).fst)
    (a : LevelPartialFiber (decoration).fst c) (nonroot : a ≠ (decoration).snd.val.root c) :
    (levelActualNonReturnDegree listing graph.val ret a.val, levelActualReturnShot graph.val ret a.val) =
    (levelActualNonReturnDegree (levelPartialFiberListing listing (decoration).fst c) ((decoration).snd.val.content c)
      (levelPartialContentReturn (decoration).fst ret c) a,
      levelActualReturnShot ((decoration).snd.val.content c) (levelPartialContentReturn (decoration).fst ret c) a) := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_interior_refined_key listing (decoration).fst (decoration).snd.val seeds ret
    (decoration).snd.property c a nonroot

theorem level_marked_graph_interior_full_degree (c : LevelPartialRoot (decoration).fst)
    (a : LevelPartialFiber (decoration).fst c) (nonroot : a ≠ (decoration).snd.val.root c) :
    bipartiteOutDegree listing graph.val a.val =
      bipartiteOutDegree (levelPartialFiberListing listing (decoration).fst c) ((decoration).snd.val.content c) a := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_interior_full_degree listing (decoration).fst (decoration).snd.val seeds ret
    (decoration).snd.property c a nonroot

end ReducibleFlow.Formal

