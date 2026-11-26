module
public import FocusMarkedComponents
public import SingleRootFocusCounting
public import SetPartitionCoefficients
public import FocusTreeEquation

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev OnlyRootFocusPairs (V : Type u) (root : V) :=
  Sigma (fun forest : OnlyRootFocusFamily V root => ForestDirectSet forest.val)

def onlyRootAssemblyPair (root : V) (data : OnlyRootFocusAssembly V root) :
    OnlyRootFocusPairs V root := ⟨⟨data.val.val.fst, data.property⟩, data.val.val.snd⟩

noncomputable def onlyRootPairAssembly (vertices : FiniteListing V) (root : V)
    (data : OnlyRootFocusPairs V root) : OnlyRootFocusAssembly V root :=
  ⟨focusAssemblyFromPair vertices ⟨data.fst.val, data.snd⟩, data.fst.property⟩

theorem only_root_pair_assembly_inverse (vertices : FiniteListing V) (root : V)
    (data : OnlyRootFocusAssembly V root) :
    onlyRootPairAssembly vertices root (onlyRootAssemblyPair root data) = data := by
  apply Subtype.ext
  exact focus_assembly_pair_assembly vertices data.val

theorem only_root_assembly_pair_inverse (vertices : FiniteListing V) (root : V)
    (data : OnlyRootFocusPairs V root) :
    onlyRootAssemblyPair root (onlyRootPairAssembly vertices root data) = data := by
  rcases data with ⟨⟨forest, onlyRoot⟩, direct⟩
  rfl

noncomputable def onlyRootAssemblyListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (OnlyRootFocusAssembly V root) :=
  subtypeListing (focusAssemblyListing vertices) _

noncomputable def onlyRootPairsListing (vertices : FiniteListing V) (root : V) :
    FiniteListing (OnlyRootFocusPairs V root) :=
  sigmaListing (onlyRootFocusListing vertices root)
    (fun forest => forestDirectListing vertices forest.val)

theorem only_root_assembly_count (vertices : FiniteListing V) (root : V) :
    finiteCardinality ⟨onlyRootAssemblyListing vertices root⟩ = weightedFocusTreeCount vertices root := by
  rw [cardinality_bijection _ ⟨onlyRootPairsListing vertices root⟩
    (onlyRootAssemblyPair root) (onlyRootPairAssembly vertices root)
    (only_root_pair_assembly_inverse vertices root) (only_root_assembly_pair_inverse vertices root)]
  exact (cardinality_sigma (onlyRootFocusListing vertices root)
    (fun forest => ⟨forestDirectListing vertices forest.val⟩) _).trans
    (only_root_weighted_tree_sum vertices root)

noncomputable def pointedOnlyRootAssemblyListing (vertices : FiniteListing V) :
    FiniteListing (Sigma (fun root : V => OnlyRootFocusAssembly V root)) :=
  sigmaListing vertices (onlyRootAssemblyListing vertices)

theorem pointed_only_root_assembly_count (vertices : FiniteListing V) :
    finiteCardinality ⟨pointedOnlyRootAssemblyListing vertices⟩ =
      FocusTreeNumber vertices.elements.length := by
  have rows := cardinality_sigma vertices (fun root => ⟨onlyRootAssemblyListing vertices root⟩)
    ⟨pointedOnlyRootAssemblyListing vertices⟩
  have changed := congrArg List.sum (List.map_congr_left
    (l := vertices.elements) (fun root _ => only_root_assembly_count vertices root))
  exact rows.trans (changed.trans (weighted_focus_tree_root_sum vertices))

noncomputable def rootMarkedFocusAssemblyListing (vertices : FiniteListing V) :
    FiniteListing (RootMarkedFocusAssembly V) :=
  subtypeListing (productListing (focusAssemblyListing vertices) vertices) _

noncomputable def rootComponentSelectionListing (vertices : FiniteListing V) :
    FiniteListing (RootComponentSelection V) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (fun selected =>
    productListing (pointedOnlyRootAssemblyListing (subtypeListing vertices selected))
      (focusAssemblyListing (subtypeListing vertices (fun v => ¬ selected v))))

/-- A marked UP root identifies exactly one component. The component is a
pointed rooted focus tree; the complement is an independent focus forest. -/
theorem root_marked_focus_subset_convolution (vertices : FiniteListing V) :
    finiteCardinality ⟨rootMarkedFocusAssemblyListing vertices⟩ =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        FocusTreeNumber (subtypeListing vertices selected).elements.length *
          FocusTopNumber (subtypeListing vertices (fun v => ¬ selected v)).elements.length)).sum := by
  let labels := markedFocusComponentLabels vertices
  rw [cardinality_bijection _ ⟨rootComponentSelectionListing vertices⟩
    labels.forward labels.backward labels.left_inverse labels.right_inverse]
  have rows := cardinality_sigma (predicateListing vertices.elements vertices.complete)
    (fun selected => ⟨productListing (pointedOnlyRootAssemblyListing (subtypeListing vertices selected))
      (focusAssemblyListing (subtypeListing vertices (fun v => ¬ selected v)))⟩)
    ⟨rootComponentSelectionListing vertices⟩
  refine rows.trans ?_
  apply congrArg List.sum
  apply List.map_congr_left
  intro selected _
  rw [cardinality_product
    ⟨pointedOnlyRootAssemblyListing (subtypeListing vertices selected)⟩
    ⟨focusAssemblyListing (subtypeListing vertices (fun v => ¬ selected v))⟩,
    pointed_only_root_assembly_count, focus_assembly_count_by_size]

theorem root_marked_focus_binomial_convolution (vertices : FiniteListing V) :
    finiteCardinality ⟨rootMarkedFocusAssemblyListing vertices⟩ =
      ((finListing (vertices.elements.length + 1)).elements.map (fun i =>
        Binomial vertices.elements.length i.val * FocusTreeNumber i.val *
          FocusTopNumber (vertices.elements.length - i.val))).sum := by
  rw [root_marked_focus_subset_convolution]
  have terms : ∀ selected : V → Prop,
      FocusTreeNumber (subtypeListing vertices selected).elements.length *
        FocusTopNumber (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
      FocusTreeNumber (selectionSize vertices.elements selected) *
        FocusTopNumber (vertices.elements.length - selectionSize vertices.elements selected) := by
    intro selected
    have split := subset_and_complement_size vertices selected
    have chosen := selection_size_listing vertices selected
    have absent : (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
        vertices.elements.length - selectionSize vertices.elements selected := by omega
    rw [absent, chosen]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (predicateListing vertices.elements vertices.complete).elements) (fun selected _ => terms selected))
  refine changed.trans ((subset_natural_size_sum vertices (fun i =>
    FocusTreeNumber i * FocusTopNumber (vertices.elements.length - i))).trans ?_)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  exact (Nat.mul_assoc _ _ _).symm

noncomputable def rootMarkedFocusSeries (n : Nat) : Int :=
  (finiteCardinality ⟨rootMarkedFocusAssemblyListing (finListing n)⟩ : Int)

theorem root_marked_focus_series_product :
    rootMarkedFocusSeries = exponentialSeriesProduct focusTreeSeries
      (exponentialSeriesExp focusTreeSeries) := by
  funext n
  unfold rootMarkedFocusSeries
  rw [root_marked_focus_binomial_convolution, fin_listing_length, ← sum_map_nat_cast]
  change ((List.finRange (n + 1)).map (fun i =>
    ((Binomial n i.val * FocusTreeNumber i.val * FocusTopNumber (n - i.val) : Nat) : Int))).sum = _
  unfold exponentialSeriesProduct
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [Int.natCast_mul, Int.natCast_mul, focus_forest_series_exponential]
  rfl

end ReducibleFlow.Formal

