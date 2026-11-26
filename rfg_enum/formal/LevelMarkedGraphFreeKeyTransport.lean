module
public import LevelMarkedFreeDegreeKeys

@[expose] public section

/-! All actual free refined keys and their complete physical histogram
transport to the canonical decoration of each original marked graph. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}

open Classical

variable (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret)

local notation "decoration" => levelMarkedGraphDecoration listing graph

theorem level_marked_graph_free_refined_key (f : LevelPartialFree (decoration).fst) :
    (levelActualNonReturnDegree listing graph.val ret f.val, levelActualReturnShot graph.val ret f.val) =
    levelFreeRefinedKey (levelPartialRootListing listing (decoration).fst) (levelPartialFreeListing listing (decoration).fst)
      (decoration).snd.val.assembly (decoration).snd.val.freeEscape (levelPartialAssemblyReturn (decoration).fst ret) f := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_free_refined_key listing (decoration).fst (decoration).snd.val seeds ret (decoration).snd.property f

theorem level_marked_graph_free_full_degree (f : LevelPartialFree (decoration).fst) :
    bipartiteOutDegree listing graph.val f.val =
    levelFreeBaseDegree (levelPartialRootListing listing (decoration).fst) (levelPartialFreeListing listing (decoration).fst)
      (decoration).snd.val.assembly (decoration).snd.val.freeEscape (levelPartialAssemblyReturn (decoration).fst ret) f +
      bitValue (levelReturnShot (decoration).snd.val.assembly (levelPartialAssemblyReturn (decoration).fst ret) f) := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_free_full_degree listing (decoration).fst (decoration).snd.val seeds ret (decoration).snd.property f

theorem level_marked_graph_free_physical_histogram (tag : Nat × Bool) :
    selectionSize (levelPartialFreeListing listing (decoration).fst).elements
      (fun f => ret ≠ some f.val ∧ (levelActualNonReturnDegree listing graph.val ret f.val,
        levelActualReturnShot graph.val ret f.val) = tag) =
    levelAssemblyPhysicalHistogram (levelPartialRootListing listing (decoration).fst) (levelPartialFreeListing listing (decoration).fst)
      (decoration).snd.val.assembly (levelPartialAssemblyReturn (decoration).fst ret)
      ⟨(decoration).snd.val.freeEscape, (decoration).snd.property.freeEscape⟩ tag := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_free_physical_histogram listing (decoration).fst (decoration).snd.val seeds ret (decoration).snd.property tag

theorem level_marked_graph_free_physical_key_list :
    ((levelPartialFreeListing listing (decoration).fst).elements.filter (fun f => decide (ret ≠ some f.val))).map
      (fun f => (levelActualNonReturnDegree listing graph.val ret f.val, levelActualReturnShot graph.val ret f.val)) =
    ((levelPartialFreeListing listing (decoration).fst).elements.filter
      (fun f => decide (levelPartialAssemblyReturn (decoration).fst ret ≠ some f))).map
        (levelFreeRefinedKey (levelPartialRootListing listing (decoration).fst) (levelPartialFreeListing listing (decoration).fst)
          (decoration).snd.val.assembly (decoration).snd.val.freeEscape (levelPartialAssemblyReturn (decoration).fst ret)) := by
  have relation := congrArg (fun g : LevelMarkedFlatGraph V h seeds ret => g.val)
    (level_marked_graph_decoration_graph listing graph)
  change levelPartialGraftRelation (decoration).fst (decoration).snd.val = graph.val at relation
  rw [← relation]
  exact level_marked_free_physical_key_list listing (decoration).fst (decoration).snd.val seeds ret (decoration).snd.property

end ReducibleFlow.Formal

