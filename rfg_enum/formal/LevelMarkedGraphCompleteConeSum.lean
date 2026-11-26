module
public import LevelSlotRecursiveConeStratumLoop

@[expose] public section

/-! Every ORIGINAL selected graph belongs to exactly one bounded cone
stratum. Both maps prove the complete outer sum at every parent size. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}
open Classical

theorem level_partial_root_count_bound (listing : FiniteListing V) (partition : LevelPartialPartition V h) :
    (levelPartialRootListing listing partition).elements.length ≤ listing.elements.length - 1 := by
  change (subtypeListing listing (fun vertex => partition.owner vertex = some vertex)).elements.length ≤ _
  rw [selection_size_listing]
  exact level_selection_excludes_point_bound listing h _ (fun vertex owned => (partition.assigned vertex vertex owned).1)

theorem level_marked_graph_cone_count_bound (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelMarkedGraphConeCount listing graph ≤ listing.elements.length - 1 :=
  level_partial_root_count_bound listing (levelMarkedGraphDecoration listing graph).fst

variable (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
  (selected : LevelMarkedFlatGraph V h seeds ret → Prop)

noncomputable def levelMarkedGraphCompleteConeLabels :
    LabelIso {graph : LevelMarkedFlatGraph V h seeds ret // selected graph}
      (Sigma (fun c : Fin (listing.elements.length - 1 + 1) => LevelMarkedGraphConeStratum listing h seeds ret c.val selected)) where
  forward := fun graph =>
    ⟨⟨levelMarkedGraphConeCount listing graph.val, Nat.lt_succ_of_le (level_marked_graph_cone_count_bound listing graph.val)⟩,
      ⟨graph.val, rfl, graph.property⟩⟩
  backward := fun indexed => ⟨indexed.snd.val, indexed.snd.property.2⟩
  left_inverse := fun _ => Subtype.ext rfl
  right_inverse := by
    rintro ⟨⟨c, bound⟩, graph, same, chosen⟩
    cases same
    rfl

theorem level_marked_graph_complete_cone_sum :
    finiteCardinality ⟨subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) selected⟩ =
    ((finListing (listing.elements.length - 1 + 1)).elements.map (fun c =>
      finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h seeds ret c.val selected⟩)).sum := by
  let labels := levelMarkedGraphCompleteConeLabels listing h seeds ret selected
  let target := sigmaListing (finListing (listing.elements.length - 1 + 1))
    (fun c => levelMarkedGraphConeStratumListing listing h seeds ret c.val selected)
  have counted := cardinality_bijection ⟨subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) selected⟩
    ⟨target⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact counted.trans (cardinality_sigma (finListing (listing.elements.length - 1 + 1))
    (fun c => ⟨levelMarkedGraphConeStratumListing listing h seeds ret c.val selected⟩) ⟨target⟩)

end ReducibleFlow.Formal

