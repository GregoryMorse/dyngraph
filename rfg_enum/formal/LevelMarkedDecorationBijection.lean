module
public import LevelMarkedDecorationExtraction

@[expose] public section

/-! Both complete family inverse identities and cardinality transport.
Finite listings witness finiteness, not the native master evaluator. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u} {h : V} {seeds : V → Prop} {ret : Option V}

theorem level_marked_graph_decoration_graph (listing : FiniteListing V) (graph : LevelMarkedFlatGraph V h seeds ret) :
    levelMarkedDecorationGraph listing h seeds ret (levelMarkedGraphDecoration listing graph) = graph := by
  apply Subtype.ext
  exact level_orbit_fixed_graft_relation_eq listing.elements listing.complete graph.property.strong
    graph.property.flat graph.property.marked graph.property.loopless

theorem level_marked_decoration_partition_recovered (listing : FiniteListing V)
    (decoration : LevelMarkedDecoration listing h seeds ret) :
    levelOrbitPartialPartition (seeds := seeds)
      ((levelMarkedDecorationGraph listing h seeds ret decoration).property.strong h) = decoration.fst := by
  exact level_partial_graft_partition_recovered listing decoration.fst decoration.snd.val decoration.snd.property.contents
    seeds (levelPartialAssemblyReturn decoration.fst ret) decoration.snd.property.assembly
    decoration.snd.property.seedNonroot decoration.snd.property.covered decoration.snd.property.roots

theorem level_marked_decoration_graph_injective (listing : FiniteListing V)
    (first second : LevelMarkedDecoration listing h seeds ret)
    (graphs : levelMarkedDecorationGraph listing h seeds ret first = levelMarkedDecorationGraph listing h seeds ret second) :
    first = second := by
  have firstPartition := level_marked_decoration_partition_recovered listing first
  have secondPartition := level_marked_decoration_partition_recovered listing second
  rw [graphs] at firstPartition
  have partitions : first.fst = second.fst := firstPartition.symm.trans secondPartition
  obtain ⟨p, a⟩ := first
  obtain ⟨q, b⟩ := second
  change p = q at partitions
  cases partitions
  have relations := congrArg (fun graph : LevelMarkedFlatGraph V h seeds ret => graph.val) graphs
  change levelPartialGraftRelation p a.val = levelPartialGraftRelation p b.val at relations
  have dataEqual := level_partial_graft_data_injective p a.val b.val a.property.contents b.property.contents
    (fun _ v => seeds v.val) (levelPartialAssemblyReturn p ret) a.property.assembly b.property.assembly
    a.property.roots b.property.roots relations
  have same : a = b := Subtype.ext dataEqual
  exact congrArg (fun cell => Sigma.mk p cell) same

theorem level_marked_decoration_graph_decoration (listing : FiniteListing V)
    (decoration : LevelMarkedDecoration listing h seeds ret) :
    levelMarkedGraphDecoration listing (levelMarkedDecorationGraph listing h seeds ret decoration) = decoration := by
  apply level_marked_decoration_graph_injective listing
  exact level_marked_graph_decoration_graph listing (levelMarkedDecorationGraph listing h seeds ret decoration)

theorem level_marked_decoration_graph_bijection (listing : FiniteListing V) :
    (∀ decoration : LevelMarkedDecoration listing h seeds ret,
      levelMarkedGraphDecoration listing (levelMarkedDecorationGraph listing h seeds ret decoration) = decoration) ∧
    (∀ graph : LevelMarkedFlatGraph V h seeds ret,
      levelMarkedDecorationGraph listing h seeds ret (levelMarkedGraphDecoration listing graph) = graph) :=
  ⟨level_marked_decoration_graph_decoration listing, level_marked_graph_decoration_graph listing⟩

noncomputable def levelMarkedFlatGraphListing (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V) :
    FiniteListing (LevelMarkedFlatGraph V h seeds ret) :=
  subtypeListing (relationListing listing.elements listing.complete) (fun E => LevelMarkedFlatSpec E h seeds ret)

noncomputable def levelMarkedDecorationListing (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V) :
    FiniteListing (LevelMarkedDecoration listing h seeds ret) :=
  listingFromCover ((levelMarkedFlatGraphListing listing h seeds ret).elements.map (levelMarkedGraphDecoration listing))
    (fun decoration => List.mem_map.mpr
      ⟨levelMarkedDecorationGraph listing h seeds ret decoration,
        (levelMarkedFlatGraphListing listing h seeds ret).complete _,
        level_marked_decoration_graph_decoration listing decoration⟩)

theorem level_marked_graph_decoration_count (listing : FiniteListing V) (h : V) (seeds : V → Prop) (ret : Option V) :
    finiteCardinality ⟨levelMarkedFlatGraphListing listing h seeds ret⟩ =
      finiteCardinality ⟨levelMarkedDecorationListing listing h seeds ret⟩ :=
  cardinality_bijection _ _ (levelMarkedGraphDecoration listing) (levelMarkedDecorationGraph listing h seeds ret)
    (level_marked_graph_decoration_graph listing) (level_marked_decoration_graph_decoration listing)

end ReducibleFlow.Formal

