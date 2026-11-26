module
public import LevelRefinedNativeSparseTables
public import ContainedSubsets
public import FlatStrongStructure

@[expose] public section

/-! Full ORIGINAL flat-graph/valid-subset double counting. Every fixed
marked subset is evaluated by the already proved genuine native FL_p. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

def LevelFlatNativeMarkPairs (listing : FiniteListing V) (h : V) (marks : Nat) :=
  Sigma (fun selected : ContainedSubset listing (fun vertex => vertex ≠ h) marks =>
    LevelMarkedFlatGraph V h selected.val none)

def LevelFlatNativeGraphPairs (listing : FiniteListing V) (h : V) (marks : Nat) :=
  Sigma (fun graph : FlatStrongGraph V h =>
    ContainedSubset listing (fun vertex => vertex ≠ h ∧ T1T2Collapse graph.val vertex) marks)

noncomputable def levelFlatNativeMarkPairsListing (listing : FiniteListing V) (h : V) (marks : Nat) :
    FiniteListing (LevelFlatNativeMarkPairs listing h marks) :=
  sigmaListing (containedSubsetListing listing (fun vertex => vertex ≠ h) marks)
    (fun selected => levelMarkedFlatGraphListing listing h selected.val none)

noncomputable def levelFlatNativeGraphPairsListing (listing : FiniteListing V) (h : V) (marks : Nat) :
    FiniteListing (LevelFlatNativeGraphPairs listing h marks) :=
  sigmaListing (flatStrongGraphListing listing h)
    (fun graph => containedSubsetListing listing (fun vertex => vertex ≠ h ∧ T1T2Collapse graph.val vertex) marks)

def levelFlatNativeMomentLabels (listing : FiniteListing V) (h : V) (marks : Nat) :
    LabelIso (LevelFlatNativeMarkPairs listing h marks) (LevelFlatNativeGraphPairs listing h marks) where
  forward := fun pair =>
    ⟨⟨pair.2.val, pair.2.property.strong, pair.2.property.flat, pair.2.property.loopless⟩,
      ⟨pair.1.val, fun vertex hit => ⟨pair.1.property.1 vertex hit, pair.2.property.marked vertex hit⟩,
        pair.1.property.2⟩⟩
  backward := fun pair =>
    ⟨⟨pair.2.val, fun vertex hit => (pair.2.property.1 vertex hit).1, pair.2.property.2⟩,
      ⟨pair.1.val, {
        seedNonroot := fun vertex hit => (pair.2.property.1 vertex hit).1
        properReturn := fun _ impossible => by cases impossible
        strong := pair.1.property.1
        flat := pair.1.property.2.1
        loopless := pair.1.property.2.2
        marked := fun vertex hit => (pair.2.property.1 vertex hit).2
        physical := fun _ impossible => by cases impossible }⟩⟩
  left_inverse := by
    rintro ⟨⟨selected, proper⟩, ⟨relation, spec⟩⟩
    rfl
  right_inverse := by
    rintro ⟨⟨relation, spec⟩, ⟨selected, proper⟩⟩
    rfl

theorem level_flat_native_mark_pairs_count (listing : FiniteListing V) (h : V) (marks : Nat) :
    finiteCardinality ⟨levelFlatNativeMarkPairsListing listing h marks⟩ =
      Binomial (listing.elements.length - 1) marks * levelRefinedNativeFixedMarkCount listing.elements.length marks := by
  let subsets := containedSubsetListing listing (fun vertex => vertex ≠ h) marks
  have count := cardinality_sigma subsets
    (fun selected => ⟨levelMarkedFlatGraphListing listing h selected.val none⟩)
    ⟨levelFlatNativeMarkPairsListing listing h marks⟩
  have fixed : ∀ selected : ContainedSubset listing (fun vertex => vertex ≠ h) marks,
      finiteCardinality ⟨levelMarkedFlatGraphListing listing h selected.val none⟩ =
        levelRefinedNativeFixedMarkCount listing.elements.length marks := by
    intro selected
    have counted := level_marked_input_native_fixed_mark_count listing h selected.val selected.property.1
    rw [selected.property.2] at counted
    exact counted
  have sizes := contained_subset_count listing (fun vertex => vertex ≠ h) marks
  rw [level_selection_nonpoint_size listing h, cardinality_from_listing _ subsets] at sizes
  exact count.trans ((congrArg List.sum (List.map_congr_left (fun selected _ => fixed selected))).trans
    ((sum_map_constant subsets.elements (levelRefinedNativeFixedMarkCount listing.elements.length marks)).trans
      (congrArg (fun size => size * levelRefinedNativeFixedMarkCount listing.elements.length marks) sizes)))

theorem level_flat_native_graph_pairs_count (listing : FiniteListing V) (h : V) (marks : Nat) :
    finiteCardinality ⟨levelFlatNativeGraphPairsListing listing h marks⟩ =
      ((flatStrongGraphListing listing h).elements.map (fun graph =>
        Binomial (selectionSize listing.elements (fun vertex => vertex ≠ h ∧ T1T2Collapse graph.val vertex)) marks)).sum := by
  have count := cardinality_sigma (flatStrongGraphListing listing h)
    (fun graph => ⟨containedSubsetListing listing (fun vertex => vertex ≠ h ∧ T1T2Collapse graph.val vertex) marks⟩)
    ⟨levelFlatNativeGraphPairsListing listing h marks⟩
  exact count.trans (congrArg List.sum (List.map_congr_left (fun graph _ => contained_subset_count listing _ marks)))

theorem level_flat_native_fixed_mark_moment (listing : FiniteListing V) (h : V) (marks : Nat) :
    Binomial (listing.elements.length - 1) marks * levelRefinedNativeFixedMarkCount listing.elements.length marks =
      ((flatStrongGraphListing listing h).elements.map (fun graph =>
        Binomial (selectionSize listing.elements (fun vertex => vertex ≠ h ∧ T1T2Collapse graph.val vertex)) marks)).sum := by
  let labels := levelFlatNativeMomentLabels listing h marks
  have pairs := cardinality_bijection ⟨levelFlatNativeMarkPairsListing listing h marks⟩
    ⟨levelFlatNativeGraphPairsListing listing h marks⟩ labels.forward labels.backward labels.left_inverse labels.right_inverse
  exact (level_flat_native_mark_pairs_count listing h marks).symm.trans
    (pairs.trans (level_flat_native_graph_pairs_count listing h marks))

end ReducibleFlow.Formal

