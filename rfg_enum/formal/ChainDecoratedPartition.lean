module
public import ChainConeRestriction
public import DecoratedPartitionBijection
public import GraftGeometry

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem grafted_top_focus_absent {h : V} (inputs : DecoratedPartition V h)
    (c : PartitionRoot inputs.partition) :
    assembledFocus (graftDecoratedLocals inputs) c.val = none ↔ inputs.top.val.fst.val c = none := by
  let child := (graftRootChildLabels inputs.partition inputs.trees).forward c
  refine Iff.trans (Iff.of_eq (congrArg (fun value : Option V => value = none)
    (assembled_focus_child (graftDecoratedLocals inputs) child.property))) ?_
  refine Iff.trans (option_map_absent Subtype.val _) ?_
  change (graftedCell inputs h).val.fst.val child = none ↔ _
  rw [grafted_root_cell]
  change Option.map (graftRootChildLabels inputs.partition inputs.trees).forward
    (inputs.top.val.fst.val ((graftRootChildLabels inputs.partition inputs.trees).backward child)) = none ↔ _
  exact option_map_absent (graftRootChildLabels inputs.partition inputs.trees).forward _

theorem grafted_inner_focus_absent {h : V} (inputs : DecoratedPartition V h)
    (c : PartitionRoot inputs.partition) (v : PartitionFiber inputs.partition c)
    (different : v ≠ partitionFiberRoot inputs.partition c) :
    assembledFocus (graftDecoratedLocals inputs) v.val = none ↔
      assembledFocus (coneStripRoot (inputs.cones c)) v = none := by
  let p := (inputs.trees c).parent v
  have child : TreeChild (inputs.trees c) p v := ⟨different, rfl⟩
  let oldChild := (graftInternalChildLabels inputs.partition inputs.trees c p).forward ⟨v, child⟩
  refine Iff.trans (Iff.of_eq (congrArg (fun value : Option V => value = none)
    (assembled_focus_child (graftDecoratedLocals inputs) oldChild.property)))
    (Iff.trans ?_ (Iff.of_eq (congrArg (fun value : Option (PartitionFiber inputs.partition c) => value = none)
      (assembled_focus_child (coneStripRoot (inputs.cones c)) child))).symm)
  refine Iff.trans (option_map_absent Subtype.val _)
    (Iff.trans ?_ (option_map_absent Subtype.val _).symm)
  change (graftedCell inputs p.val).val.fst.val oldChild = none ↔ _
  rw [grafted_fiber_cell inputs c p]
  change Option.map (graftInternalChildLabels inputs.partition inputs.trees c p).forward
    (((inputs.cones c).assemblies p).val.fst.val
      ((graftInternalChildLabels inputs.partition inputs.trees c p).backward oldChild)) = none ↔ _
  exact option_map_absent (graftInternalChildLabels inputs.partition inputs.trees c p).forward _

/-- The marked child root is selected by the label partition, and the
whole global UP condition decomposes into two independent local conditions. -/
theorem grafted_all_up_mark_iff {h : V} (vertices : FiniteListing V)
    (inputs : DecoratedPartition V h) (c : PartitionRoot inputs.partition)
    (point : PartitionFiber inputs.partition c) :
    AllUpTreeChain (graftDecoratedGrammar inputs).tree (graftDecoratedGrammar inputs).focus point.val ↔
      inputs.top.val.fst.val c = none ∧
        AllUpTreeChain (inputs.trees c) (assembledFocus (coneStripRoot (inputs.cones c))) point := by
  let tree := graftPartitionTree inputs.partition inputs.trees
  have child : TreeChild tree h c.val := (graft_root_child_iff inputs.partition inputs.trees).mpr c.property
  have pointInside : TreeCone tree c.val point.val :=
    (graft_block_cone_iff inputs.partition inputs.trees c point.val).mpr point.property
  change AllUpTreeChain tree (assembledFocus (graftDecoratedLocals inputs)) point.val ↔ _
  constructor
  · intro chain
    refine ⟨(grafted_top_focus_absent inputs c).mp (chain c.val pointInside c.property.1), ?_⟩
    intro p member different
    apply (grafted_inner_focus_absent inputs c p different).mp
    exact chain p.val ((graft_reach_internal_iff inputs.partition inputs.trees c p point).mpr member)
      (partition_fiber_ne_root inputs.partition c p)
  · intro ⟨topRoot, innerChain⟩ p ancestor different
    have insideAncestor := tree_ancestor_in_root_child vertices tree child pointInside ancestor different
    let p' : PartitionFiber inputs.partition c :=
      ⟨p, (graft_block_cone_iff inputs.partition inputs.trees c p).mp insideAncestor⟩
    by_cases atChild : p = c.val
    · subst p
      exact (grafted_top_focus_absent inputs c).mpr topRoot
    · have notLocalRoot : p' ≠ partitionFiberRoot inputs.partition c :=
        fun same => atChild (congrArg Subtype.val same)
      exact (grafted_inner_focus_absent inputs c p' notLocalRoot).mpr
        (innerChain p' ((graft_reach_internal_iff inputs.partition inputs.trees c p' point).mp ancestor) notLocalRoot)

abbrev MarkedDecoratedPoint {h : V} (inputs : DecoratedPartition V h) :=
  Sigma (fun c : PartitionRoot inputs.partition =>
    {point : PartitionFiber inputs.partition c //
      inputs.top.val.fst.val c = none ∧
        AllUpTreeChain (inputs.trees c) (assembledFocus (coneStripRoot (inputs.cones c))) point})

abbrev ChainDecoratedPartition (V : Type u) (h : V) :=
  Sigma (fun inputs : DecoratedPartition V h => MarkedDecoratedPoint inputs)

noncomputable def chainDecoratedToGrammar {h : V} (vertices : FiniteListing V)
    (data : ChainDecoratedPartition V h) : ChainMarkedGrammar V h :=
  ⟨(graftDecoratedGrammar data.fst, data.snd.snd.val.val),
    partition_fiber_ne_root data.fst.partition data.snd.fst data.snd.snd.val,
    (grafted_all_up_mark_iff vertices data.fst data.snd.fst data.snd.snd.val).mpr data.snd.snd.property⟩

noncomputable def chainGrammarToDecorated {h : V} (vertices : FiniteListing V)
    (data : ChainMarkedGrammar V h) : ChainDecoratedPartition V h := by
  let inputs := grammarToDecoratedPartition vertices data.val.fst
  let c := partitionBlock inputs.partition data.val.snd data.property.1
  let point : PartitionFiber inputs.partition c := ⟨data.val.snd, rfl⟩
  have chain : AllUpTreeChain (graftDecoratedGrammar inputs).tree
      (graftDecoratedGrammar inputs).focus point.val := by
    rw [graft_extract_decorated]
    exact data.property.2
  exact ⟨inputs, c, ⟨point, (grafted_all_up_mark_iff vertices inputs c point).mp chain⟩⟩

theorem chain_grammar_decorated_grammar {h : V} (vertices : FiniteListing V)
    (data : ChainMarkedGrammar V h) :
    chainDecoratedToGrammar vertices (chainGrammarToDecorated vertices data) = data := by
  apply Subtype.ext
  apply Prod.ext
  · exact graft_extract_decorated vertices data.val.fst
  · rfl

theorem marked_decorated_point_ext {h : V} (inputs : DecoratedPartition V h)
    (first second : MarkedDecoratedPoint inputs) (same : first.snd.val.val = second.snd.val.val) :
    first = second := by
  have roots : first.fst = second.fst := Subtype.ext
    (first.snd.val.property.symm.trans ((congrArg inputs.partition.owner same).trans second.snd.val.property))
  rcases first with ⟨firstRoot, firstPoint⟩
  rcases second with ⟨secondRoot, secondPoint⟩
  cases roots
  apply congrArg (Sigma.mk firstRoot)
  exact Subtype.ext (Subtype.ext same)

theorem chain_decorated_ext {h : V} {first second : ChainDecoratedPartition V h}
    (sameInputs : first.fst = second.fst) (samePoint : first.snd.snd.val.val = second.snd.snd.val.val) :
    first = second := by
  rcases first with ⟨firstInputs, firstPoint⟩
  rcases second with ⟨secondInputs, secondPoint⟩
  cases sameInputs
  exact congrArg (Sigma.mk firstInputs) (marked_decorated_point_ext firstInputs firstPoint secondPoint samePoint)

theorem chain_decorated_grammar_decorated {h : V} (vertices : FiniteListing V)
    (data : ChainDecoratedPartition V h) :
    chainGrammarToDecorated vertices (chainDecoratedToGrammar vertices data) = data := by
  apply chain_decorated_ext
  · exact extract_graft_decorated vertices data.fst
  · rfl

noncomputable def chainDecoratedPartitionListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (ChainDecoratedPartition V h) :=
  listingFromCover ((chainMarkedGrammarListing vertices h).elements.map (chainGrammarToDecorated vertices))
    (fun data => List.mem_map.mpr ⟨chainDecoratedToGrammar vertices data,
      (chainMarkedGrammarListing vertices h).complete _, chain_decorated_grammar_decorated vertices data⟩)

theorem chain_marked_graph_decorated_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      finiteCardinality ⟨chainDecoratedPartitionListing vertices h⟩ :=
  (chain_marked_graph_grammar_count vertices h).trans
    (cardinality_bijection _ _ (chainGrammarToDecorated vertices) (chainDecoratedToGrammar vertices)
      (chain_grammar_decorated_grammar vertices) (chain_decorated_grammar_decorated vertices))

end ReducibleFlow.Formal

