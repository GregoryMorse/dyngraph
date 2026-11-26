module
public import RootSubsetCounts

@[expose] public section

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def StrongSimpleGraph (V : Type u) := {E : V → V → Prop // Strong E ∧ Loopless E}

noncomputable def strongSimpleGraphListing (listing : FiniteListing V) :
    FiniteListing (StrongSimpleGraph V) :=
  subtypeListing (relationListing listing.elements listing.complete) _

def RootMomentPairs (listing : FiniteListing V) (s : Nat) :=
  Sigma (fun selected : {P : V → Prop // selectionSize listing.elements P = s} =>
    RootSubsetGraph V selected.val)

noncomputable def rootMomentPairsListing (listing : FiniteListing V) (s : Nat) :
    FiniteListing (RootMomentPairs listing s) :=
  sigmaListing (subsetSizeListing listing s) (fun selected => rootSubsetGraphListing listing selected.val)

def GraphMomentPairs (listing : FiniteListing V) (s : Nat) :=
  Sigma (fun graph : StrongSimpleGraph V => ContainedSubset listing (T1T2Collapse graph.val) s)

noncomputable def graphMomentPairsListing (listing : FiniteListing V) (s : Nat) :
    FiniteListing (GraphMomentPairs listing s) :=
  sigmaListing (strongSimpleGraphListing listing)
    (fun graph => containedSubsetListing listing (T1T2Collapse graph.val) s)

def rootMomentToGraphMoment (listing : FiniteListing V) (s : Nat)
    (pair : RootMomentPairs listing s) : GraphMomentPairs listing s :=
  ⟨⟨pair.2.val, pair.2.property.1, pair.2.property.2.1⟩,
    ⟨pair.1.val, pair.2.property.2.2, pair.1.property⟩⟩

def graphMomentToRootMoment (listing : FiniteListing V) (s : Nat)
    (pair : GraphMomentPairs listing s) : RootMomentPairs listing s :=
  ⟨⟨pair.2.val, pair.2.property.2⟩,
    ⟨pair.1.val, pair.1.property.1, pair.1.property.2, pair.2.property.1⟩⟩

theorem graph_root_moment_roundtrip (listing : FiniteListing V) (s : Nat)
    (pair : RootMomentPairs listing s) :
    graphMomentToRootMoment listing s (rootMomentToGraphMoment listing s pair) = pair := by
  cases pair with
  | mk selected graph =>
    cases selected
    cases graph
    rfl

theorem root_graph_moment_roundtrip (listing : FiniteListing V) (s : Nat)
    (pair : GraphMomentPairs listing s) :
    rootMomentToGraphMoment listing s (graphMomentToRootMoment listing s pair) = pair := by
  cases pair with
  | mk graph selected =>
    cases graph
    cases selected
    rfl

theorem moment_pairs_bijection (listing : FiniteListing V) (s : Nat) :
    finiteCardinality ⟨rootMomentPairsListing listing s⟩ =
      finiteCardinality ⟨graphMomentPairsListing listing s⟩ :=
  cardinality_bijection _ _ (rootMomentToGraphMoment listing s) (graphMomentToRootMoment listing s)
    (graph_root_moment_roundtrip listing s) (root_graph_moment_roundtrip listing s)

theorem root_moment_pairs_count (listing : FiniteListing V) (fixed : V → Prop) :
    finiteCardinality ⟨rootMomentPairsListing listing (selectionSize listing.elements fixed)⟩ =
      Binomial listing.elements.length (selectionSize listing.elements fixed) * RootSubsetNumber listing fixed := by
  let subsets := subsetSizeListing listing (selectionSize listing.elements fixed)
  have count := cardinality_sigma subsets
    (fun selected => ⟨rootSubsetGraphListing listing selected.val⟩)
    ⟨rootMomentPairsListing listing (selectionSize listing.elements fixed)⟩
  have constant : ∀ selected : {P : V → Prop // selectionSize listing.elements P = selectionSize listing.elements fixed},
      RootSubsetNumber listing selected.val = RootSubsetNumber listing fixed :=
    fun selected => root_subset_number_equal_size listing selected.val fixed selected.property
  change finiteCardinality _ = (subsets.elements.map (fun selected => RootSubsetNumber listing selected.val)).sum at count
  have subsetCount := finite_subset_size_count listing (selectionSize listing.elements fixed)
  rw [cardinality_from_listing _ subsets] at subsetCount
  exact count.trans ((congrArg List.sum (List.map_congr_left (fun selected _ => constant selected))).trans
    ((sum_map_constant subsets.elements (RootSubsetNumber listing fixed)).trans
      (congrArg (fun size => size * RootSubsetNumber listing fixed) subsetCount)))

theorem valid_header_number_selection_size (listing : FiniteListing V) (E : V → V → Prop) :
    ValidHeaderNumber listing E = selectionSize listing.elements (T1T2Collapse E) :=
  (cardinality_from_listing _ (validHeaderListing listing E)).trans
    (selection_size_listing listing (T1T2Collapse E))

theorem valid_header_number_bound (listing : FiniteListing V) (E : V → V → Prop) :
    ValidHeaderNumber listing E ≤ listing.elements.length := by
  classical
  rw [valid_header_number_selection_size]
  exact List.length_filter_le _ _

theorem graph_moment_pairs_count (listing : FiniteListing V) (s : Nat) :
    finiteCardinality ⟨graphMomentPairsListing listing s⟩ =
      ((strongSimpleGraphListing listing).elements.map
        (fun graph => Binomial (ValidHeaderNumber listing graph.val) s)).sum := by
  have count := cardinality_sigma (strongSimpleGraphListing listing)
    (fun graph => ⟨containedSubsetListing listing (T1T2Collapse graph.val) s⟩)
    ⟨graphMomentPairsListing listing s⟩
  have pointwise : ∀ graph : StrongSimpleGraph V,
      finiteCardinality ⟨containedSubsetListing listing (T1T2Collapse graph.val) s⟩ =
        Binomial (ValidHeaderNumber listing graph.val) s := by
    intro graph
    rw [contained_subset_count, valid_header_number_selection_size]
  exact count.trans (congrArg List.sum (List.map_congr_left (fun graph _ => pointwise graph)))

/-- Double counting the actual pairs (strong graph, valid s-subset),
before grouping the graph side by its header-distribution stratum. -/
theorem fixed_subset_moment_mass (listing : FiniteListing V) (fixed : V → Prop) :
    Binomial listing.elements.length (selectionSize listing.elements fixed) * RootSubsetNumber listing fixed =
      ((strongSimpleGraphListing listing).elements.map
        (fun graph => Binomial (ValidHeaderNumber listing graph.val)
          (selectionSize listing.elements fixed))).sum :=
  (root_moment_pairs_count listing fixed).symm.trans
    ((moment_pairs_bijection listing _).trans (graph_moment_pairs_count listing _))

end ReducibleFlow.Formal

