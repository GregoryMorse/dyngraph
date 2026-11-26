module
public import LevelMarkedReturnInDegrees

@[expose] public section

/-! Full return in-degree of every original marked graph, transported
through its exactly reconstructed canonical independent decoration. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}

variable (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret)

local notation "decoration" => levelMarkedGraphDecoration listing graph

theorem level_marked_graph_return_in_degree_decomposition :
    levelActualReturnInDegree listing graph.val ret =
    bitValue ((levelAssemblyPlainKey (levelPartialRootListing listing (decoration).fst)
      (levelPartialFreeListing listing (decoration).fst) (decoration).snd.val.assembly
      (levelPartialAssemblyReturn (decoration).fst ret)).2.2) +
    ((levelPartialRootListing listing (decoration).fst).elements.map (fun c =>
      levelActualReturnInDegree (levelPartialFiberListing listing (decoration).fst c)
        ((decoration).snd.val.content c) (levelPartialContentReturn (decoration).fst ret c))).sum +
    (levelAssemblyPlainKey (levelPartialRootListing listing (decoration).fst)
      (levelPartialFreeListing listing (decoration).fst) (decoration).snd.val.assembly
      (levelPartialAssemblyReturn (decoration).fst ret)).2.1 := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_return_in_degree_decomposition listing (decoration).fst (decoration).snd.val seeds ret
    (decoration).snd.property

end ReducibleFlow.Formal

