module
public import ChainMarkedTreeCounting
public import ConeCounting

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev ChainConeLocalData {h : V} (tree : RootedParentTree V h) (point : V) :=
  {cone : ConeTreeLocalData tree //
    AllUpTreeChain tree (assembledFocus (coneStripRoot cone)) point}

abbrev ChainRootedConeData (V : Type u) (h : V) :=
  Sigma (fun tree : RootedParentTree V h =>
    Sigma (fun point : {v : V // v ≠ h} => ChainConeLocalData tree point.val))

noncomputable def chainConeToRootChoices {h : V} (data : ChainRootedConeData V h) :
    AllChainTreeData V h × Bool :=
  (⟨data.fst, data.snd.fst, ⟨coneStripRoot data.snd.snd.val, data.snd.snd.property⟩⟩,
    (coneRootBit data.snd.snd.val).val)

noncomputable def chainRootChoicesToCone {h : V} (data : AllChainTreeData V h × Bool) :
    ChainRootedConeData V h := by
  let tree := data.fst.fst
  let point := data.fst.snd.fst
  let inputs := data.fst.snd.snd
  let bit := freeConeRootBit tree ⟨point.val, point.property⟩ data.snd
  let cone := coneRestoreRoot inputs.val bit
  have stripped : coneStripRoot cone = inputs.val := cone_strip_restore inputs.val bit
  exact ⟨tree, point, ⟨cone, stripped.symm ▸ inputs.property⟩⟩

theorem chain_cone_root_choices_cone {h : V} (data : ChainRootedConeData V h) :
    chainRootChoicesToCone (chainConeToRootChoices data) = data := by
  rcases data with ⟨tree, point, cone⟩
  apply congrArg (fun changed : ChainConeLocalData tree point.val =>
    (⟨tree, point, changed⟩ : ChainRootedConeData V h))
  apply Subtype.ext
  change coneRestoreRoot (coneStripRoot cone.val)
    (freeConeRootBit tree ⟨point.val, point.property⟩ (coneRootBit cone.val).val) = cone.val
  rw [free_cone_bit_projection]
  exact cone_restore_strip cone.val

theorem chain_root_choices_cone_root_choices {h : V} (data : AllChainTreeData V h × Bool) :
    chainConeToRootChoices (chainRootChoicesToCone data) = data := by
  rcases data with ⟨⟨tree, point, inputs⟩, bit⟩
  apply Prod.ext
  · apply congrArg (fun changed : ChainTreeLocalData tree point.val =>
      (⟨tree, point, changed⟩ : AllChainTreeData V h))
    exact Subtype.ext (cone_strip_restore inputs.val _)
  · exact congrArg Subtype.val (cone_bit_restore inputs.val _)

noncomputable def chainRootedConeListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (ChainRootedConeData V h) :=
  listingFromCover
    ((productListing (allChainTreeListing vertices h) boolListing).elements.map chainRootChoicesToCone)
    (fun cone => List.mem_map.mpr ⟨chainConeToRootChoices cone,
      (productListing (allChainTreeListing vertices h) boolListing).complete _, chain_cone_root_choices_cone cone⟩)

/-- For a proper marked point, the cone root is necessarily internal. Its
outgoing escape bit is therefore free, independently of every UP constraint. -/
theorem chain_rooted_cone_count (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨chainRootedConeListing vertices h⟩ =
      2 * finiteCardinality (chain_marked_flat_graphs_finite vertices h) := by
  rw [cardinality_bijection _ ⟨productListing (allChainTreeListing vertices h) boolListing⟩
    chainConeToRootChoices chainRootChoicesToCone chain_cone_root_choices_cone chain_root_choices_cone_root_choices]
  rw [cardinality_product ⟨allChainTreeListing vertices h⟩ ⟨boolListing⟩]
  have two : finiteCardinality ⟨boolListing⟩ = 2 := cardinality_from_listing _ boolListing
  have treeCount : finiteCardinality ⟨allChainTreeListing vertices h⟩ =
      finiteCardinality ⟨chainMarkedGrammarListing vertices h⟩ :=
    cardinality_bijection _ _ chainTreeDataToGrammar (chainGrammarToTreeData vertices)
      (chain_tree_grammar_tree vertices) (chain_grammar_tree_grammar vertices)
  rw [two, treeCount, ← chain_marked_graph_grammar_count, Nat.mul_comm]

abbrev MarkedRootedConeData (V : Type u) (h : V) :=
  Sigma (fun tree : RootedParentTree V h =>
    Sigma (fun point : V => ChainConeLocalData tree point))

theorem all_up_tree_root {h : V} (tree : RootedParentTree V h) (focus : V → Option V) :
    AllUpTreeChain tree focus h :=
  fun _ member different => False.elim (different (tree_cone_root_only tree member))

noncomputable def markedConeRootSplit {h : V} (data : MarkedRootedConeData V h) :
    Sum (RootedConeData V h) (ChainRootedConeData V h) := by
  classical
  exact if same : data.snd.fst = h then .inl ⟨data.fst, data.snd.snd.val⟩
    else .inr ⟨data.fst, ⟨data.snd.fst, same⟩, data.snd.snd⟩

def markedConeRootJoin {h : V} (data : Sum (RootedConeData V h) (ChainRootedConeData V h)) :
    MarkedRootedConeData V h :=
  match data with
  | .inl cone => ⟨cone.fst, h, ⟨cone.snd, all_up_tree_root cone.fst _⟩⟩
  | .inr cone => ⟨cone.fst, cone.snd.fst.val, cone.snd.snd⟩

theorem marked_cone_root_join_split {h : V} (data : MarkedRootedConeData V h) :
    markedConeRootJoin (markedConeRootSplit data) = data := by
  classical
  rcases data with ⟨tree, point, cone⟩
  by_cases same : point = h
  · subst point
    simp [markedConeRootSplit, markedConeRootJoin]
  · simp [markedConeRootSplit, markedConeRootJoin, same]

theorem marked_cone_root_split_join {h : V}
    (data : Sum (RootedConeData V h) (ChainRootedConeData V h)) :
    markedConeRootSplit (markedConeRootJoin data) = data := by
  classical
  cases data with
  | inl cone =>
    rcases cone with ⟨tree, inputs⟩
    simp [markedConeRootJoin, markedConeRootSplit]
  | inr cone =>
    rcases cone with ⟨tree, point, inputs⟩
    simp [markedConeRootJoin, markedConeRootSplit, point.property]

noncomputable def markedRootedConeListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (MarkedRootedConeData V h) :=
  sigmaListing (rootedParentTreeListing vertices h) (fun tree =>
    sigmaListing vertices (fun _ => subtypeListing (coneTreeLocalListing vertices tree) _))

/-- The root-marked case is an ordinary cone. All other marked cases are
exactly twice the actual all-UP-marked flat graph family. This is the
finite-family bridge behind M = G + 2 x P after choosing the cone root. -/
theorem marked_rooted_cone_count_split (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨markedRootedConeListing vertices h⟩ =
      finiteCardinality ⟨rootedConeDataListing vertices h⟩ +
        2 * finiteCardinality (chain_marked_flat_graphs_finite vertices h) := by
  rw [cardinality_bijection _ ⟨sumListing (rootedConeDataListing vertices h) (chainRootedConeListing vertices h)⟩
    markedConeRootSplit markedConeRootJoin marked_cone_root_join_split marked_cone_root_split_join]
  rw [cardinality_sum ⟨rootedConeDataListing vertices h⟩ ⟨chainRootedConeListing vertices h⟩,
    chain_rooted_cone_count]

end ReducibleFlow.Formal

