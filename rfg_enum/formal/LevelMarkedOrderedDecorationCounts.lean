module
public import LevelPartialRemainingSlotSelections
public import PermutationWords
public import ExponentialFactorials

@[expose] public section

/-! Complete actual decorations with an order of their cone roots.
For each source graph/key stratum with c cones, their count is exactly
c! times the original graph count. No individual ordered term is divided. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def levelMarkedDecorationConeCount (listing : FiniteListing V) {h : V} {seeds : V → Prop} {ret : Option V}
    (decoration : LevelMarkedDecoration listing h seeds ret) : Nat :=
  (levelPartialRootListing listing decoration.fst).elements.length

noncomputable def levelMarkedGraphConeCount (listing : FiniteListing V) {h : V} {seeds : V → Prop} {ret : Option V}
    (graph : LevelMarkedFlatGraph V h seeds ret) : Nat :=
  levelMarkedDecorationConeCount listing (levelMarkedGraphDecoration listing graph)

abbrev LevelMarkedGraphConeStratum (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
    (c : Nat) (selected : LevelMarkedFlatGraph V h seeds ret → Prop) :=
  {graph : LevelMarkedFlatGraph V h seeds ret // levelMarkedGraphConeCount listing graph = c ∧ selected graph}

abbrev LevelMarkedDecorationConeStratum (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
    (c : Nat) (selected : LevelMarkedFlatGraph V h seeds ret → Prop) :=
  {decoration : LevelMarkedDecoration listing h seeds ret // levelMarkedDecorationConeCount listing decoration = c ∧
    selected (levelMarkedDecorationGraph listing h seeds ret decoration)}

noncomputable def levelMarkedGraphConeStratumListing (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
    (c : Nat) (selected : LevelMarkedFlatGraph V h seeds ret → Prop) :
    FiniteListing (LevelMarkedGraphConeStratum listing h seeds ret c selected) :=
  subtypeListing (levelMarkedFlatGraphListing listing h seeds ret) _

noncomputable def levelMarkedDecorationConeStratumListing (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
    (c : Nat) (selected : LevelMarkedFlatGraph V h seeds ret → Prop) :
    FiniteListing (LevelMarkedDecorationConeStratum listing h seeds ret c selected) :=
  subtypeListing (levelMarkedDecorationListing listing h seeds ret) _

variable (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V)
  (c : Nat) (selected : LevelMarkedFlatGraph V h seeds ret → Prop)

noncomputable def levelMarkedConeStratumExtract (graph : LevelMarkedGraphConeStratum listing h seeds ret c selected) :
    LevelMarkedDecorationConeStratum listing h seeds ret c selected := by
  refine ⟨levelMarkedGraphDecoration listing graph.val, graph.property.1, ?_⟩
  rw [level_marked_graph_decoration_graph]
  exact graph.property.2

noncomputable def levelMarkedConeStratumGraft (decoration : LevelMarkedDecorationConeStratum listing h seeds ret c selected) :
    LevelMarkedGraphConeStratum listing h seeds ret c selected := by
  refine ⟨levelMarkedDecorationGraph listing h seeds ret decoration.val, ?_, decoration.property.2⟩
  change levelMarkedDecorationConeCount listing
    (levelMarkedGraphDecoration listing (levelMarkedDecorationGraph listing h seeds ret decoration.val)) = c
  rw [level_marked_decoration_graph_decoration]
  exact decoration.property.1

theorem level_marked_cone_stratum_graft_extract (graph : LevelMarkedGraphConeStratum listing h seeds ret c selected) :
    levelMarkedConeStratumGraft listing h seeds ret c selected (levelMarkedConeStratumExtract listing h seeds ret c selected graph) = graph :=
  Subtype.ext (level_marked_graph_decoration_graph listing graph.val)

theorem level_marked_cone_stratum_extract_graft (decoration : LevelMarkedDecorationConeStratum listing h seeds ret c selected) :
    levelMarkedConeStratumExtract listing h seeds ret c selected (levelMarkedConeStratumGraft listing h seeds ret c selected decoration) = decoration :=
  Subtype.ext (level_marked_decoration_graph_decoration listing decoration.val)

theorem level_marked_cone_stratum_graph_decoration_count :
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h seeds ret c selected⟩ =
    finiteCardinality ⟨levelMarkedDecorationConeStratumListing listing h seeds ret c selected⟩ :=
  cardinality_bijection _ _ (levelMarkedConeStratumExtract listing h seeds ret c selected)
    (levelMarkedConeStratumGraft listing h seeds ret c selected)
    (level_marked_cone_stratum_graft_extract listing h seeds ret c selected)
    (level_marked_cone_stratum_extract_graft listing h seeds ret c selected)

abbrev LevelMarkedOrderedConeDecorations :=
  Sigma (fun decoration : LevelMarkedDecorationConeStratum listing h seeds ret c selected =>
    PermutationWord (levelPartialRootListing listing decoration.val.fst).elements)

noncomputable def levelMarkedOrderedConeDecorationsListing :
    FiniteListing (LevelMarkedOrderedConeDecorations listing h seeds ret c selected) :=
  sigmaListing (levelMarkedDecorationConeStratumListing listing h seeds ret c selected)
    (fun decoration => permutationWordListing (levelPartialRootListing listing decoration.val.fst).elements
      (levelPartialRootListing listing decoration.val.fst).nodup)

theorem level_marked_ordered_cone_decorations_scaled :
    finiteCardinality ⟨levelMarkedOrderedConeDecorationsListing listing h seeds ret c selected⟩ =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h seeds ret c selected⟩ * Factorial c := by
  let roots := fun decoration : LevelMarkedDecorationConeStratum listing h seeds ret c selected =>
    levelPartialRootListing listing decoration.val.fst
  rw [cardinality_sigma (levelMarkedDecorationConeStratumListing listing h seeds ret c selected)
    (fun decoration => ⟨permutationWordListing (roots decoration).elements (roots decoration).nodup⟩)]
  have orders (decoration : LevelMarkedDecorationConeStratum listing h seeds ret c selected) :
      finiteCardinality ⟨permutationWordListing (roots decoration).elements (roots decoration).nodup⟩ = Factorial c := by
    rw [permutation_word_factorial (roots decoration).elements (roots decoration).nodup]
    exact congrArg Factorial decoration.property.1
  simp only [orders]
  rw [sum_map_constant, ← cardinality_from_listing
    ⟨levelMarkedDecorationConeStratumListing listing h seeds ret c selected⟩
    (levelMarkedDecorationConeStratumListing listing h seeds ret c selected),
    ← level_marked_cone_stratum_graph_decoration_count]

theorem level_marked_ordered_cone_decorations_quotient :
    finiteCardinality ⟨levelMarkedOrderedConeDecorationsListing listing h seeds ret c selected⟩ / Factorial c =
    finiteCardinality ⟨levelMarkedGraphConeStratumListing listing h seeds ret c selected⟩ := by
  rw [level_marked_ordered_cone_decorations_scaled]
  exact Nat.mul_div_cancel _ (factorial_positive c)

end ReducibleFlow.Formal

