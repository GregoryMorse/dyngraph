module
public import LevelMarkedEntryDegreeKeys

@[expose] public section

/-! Actual source graph keys equal the proved formulas on their canonical
independent decoration, using exact original-label reconstruction. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}

variable (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret)

local notation "decoration" => levelMarkedGraphDecoration listing graph

theorem level_marked_graph_root_refined_key (c : LevelPartialRoot (decoration).fst) :
    (levelActualNonReturnDegree listing graph.val ret c.val, levelActualReturnShot graph.val ret c.val) =
    (levelConeContentDegree listing (decoration).fst (decoration).snd.val c -
      bitValue (levelConeContentReturnShot (decoration).fst (decoration).snd.val ret c) +
      bitValue ((decoration).snd.val.ownEscape c),
      levelConeContentReturnShot (decoration).fst (decoration).snd.val ret c) := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_root_refined_key listing (decoration).fst (decoration).snd.val seeds ret
    (decoration).snd.property c

theorem level_marked_graph_root_full_degree (c : LevelPartialRoot (decoration).fst) :
    bipartiteOutDegree listing graph.val c.val = levelConeContentDegree listing (decoration).fst (decoration).snd.val c +
      bitValue ((decoration).snd.val.ownEscape c) := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_root_full_degree listing (decoration).fst (decoration).snd.val seeds ret
    (decoration).snd.property c

theorem level_marked_graph_entry_key :
    (bipartiteOutDegree listing graph.val h, levelActualReturnShot graph.val ret h) =
    ((levelAssemblyPlainKey (levelPartialRootListing listing (decoration).fst)
        (levelPartialFreeListing listing (decoration).fst) (decoration).snd.val.assembly
        (levelPartialAssemblyReturn (decoration).fst ret)).1,
      (levelAssemblyPlainKey (levelPartialRootListing listing (decoration).fst)
        (levelPartialFreeListing listing (decoration).fst) (decoration).snd.val.assembly
        (levelPartialAssemblyReturn (decoration).fst ret)).2.2) := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_entry_key listing (decoration).fst (decoration).snd.val seeds ret (decoration).snd.property

end ReducibleFlow.Formal

