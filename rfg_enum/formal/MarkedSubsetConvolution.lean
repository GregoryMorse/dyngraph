module
public import UpConeLayerComposition
public import SetPartitionCoefficients

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

abbrev NonrootBlock (V : Type u) (h : V) := {selected : V → Prop // ¬ selected h}
abbrev BlockRootChoices (V : Type u) (h : V) :=
  Sigma (fun block : NonrootBlock V h => {v : V // block.val v})

def rootFirstToBlockRoot {h : V} (data : PointedSelectedBlock V h) : BlockRootChoices V h :=
  ⟨⟨data.snd.val, data.snd.property.1⟩, ⟨data.fst.val, data.snd.property.2⟩⟩

def blockRootToRootFirst {h : V} (data : BlockRootChoices V h) : PointedSelectedBlock V h :=
  ⟨⟨data.snd.val, fun same => data.fst.property ((congrArg data.fst.val same).mp data.snd.property)⟩,
    ⟨data.fst.val, data.fst.property, data.snd.property⟩⟩

theorem root_first_block_root_back {h : V} (data : PointedSelectedBlock V h) :
    blockRootToRootFirst (rootFirstToBlockRoot data) = data := by
  rcases data with ⟨root, block⟩
  rfl

theorem root_first_block_root_forward {h : V} (data : BlockRootChoices V h) :
    rootFirstToBlockRoot (blockRootToRootFirst data) = data := by
  rcases data with ⟨block, root⟩
  rfl

def blockRootLabels {h : V} : LabelIso (PointedSelectedBlock V h) (BlockRootChoices V h) :=
  ⟨rootFirstToBlockRoot, blockRootToRootFirst, root_first_block_root_back, root_first_block_root_forward⟩

noncomputable def nonrootBlockListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (NonrootBlock V h) :=
  subtypeListing (predicateListing vertices.elements vertices.complete) _

noncomputable def blockRootChoicesListing (vertices : FiniteListing V) (h : V) :
    FiniteListing (BlockRootChoices V h) :=
  sigmaListing (nonrootBlockListing vertices h) (fun block => subtypeListing vertices block.val)

theorem chain_marked_graph_nonroot_subset_sum (vertices : FiniteListing V) (h : V) :
    finiteCardinality (chain_marked_flat_graphs_finite vertices h) =
      ((nonrootBlockListing vertices h).elements.map (fun block =>
        (subtypeListing vertices block.val).elements.length *
          MarkedRootedConeNumber (subtypeListing vertices block.val).elements.length *
          UpConeLayerNumber ((subtypeListing vertices (fun v => ¬ block.val v)).elements.length - 1))).sum := by
  rw [chain_marked_graph_pointed_block_sum]
  have terms := congrArg List.sum (List.map_congr_left
    (l := (pointedSelectedBlockListing vertices h).elements)
    (fun block _ => congrArg (fun count =>
      MarkedRootedConeNumber (blockListing vertices block.snd).elements.length * count)
      (up_cone_layer_weight_by_size (complementListing vertices block.snd) (complementRoot block.snd))))
  refine terms.trans ?_
  have reindex := weighted_sum_relabel (pointedSelectedBlockListing vertices h)
    (blockRootChoicesListing vertices h) blockRootLabels
    (fun block => MarkedRootedConeNumber (blockListing vertices block.snd).elements.length *
      UpConeLayerNumber ((complementListing vertices block.snd).elements.length - 1))
    (fun data => MarkedRootedConeNumber (subtypeListing vertices data.fst.val).elements.length *
      UpConeLayerNumber ((subtypeListing vertices (fun v => ¬ data.fst.val v)).elements.length - 1))
    (fun _ => rfl)
  refine reindex.trans ?_
  have rows := weighted_sigma_sum (nonrootBlockListing vertices h)
    (fun block => subtypeListing vertices block.val)
    (fun data : BlockRootChoices V h =>
      MarkedRootedConeNumber (subtypeListing vertices data.fst.val).elements.length *
        UpConeLayerNumber ((subtypeListing vertices (fun v => ¬ data.fst.val v)).elements.length - 1))
  refine rows.trans (congrArg List.sum (List.map_congr_left (fun block _ => ?_)))
  dsimp only
  rw [sum_map_constant]
  exact (Nat.mul_assoc _ _ _).symm

def sumNonrootBlock (selected : V → Prop) : NonrootBlock (Sum Unit V) (Sum.inl ()) :=
  ⟨fun v => match v with | .inl _ => False | .inr v => selected v, fun impossible => impossible⟩

def sumNonrootBlockLabels (V : Type u) :
    LabelIso (V → Prop) (NonrootBlock (Sum Unit V) (Sum.inl ())) where
  forward := sumNonrootBlock
  backward block := fun v => block.val (.inr v)
  left_inverse _ := rfl
  right_inverse block := by
    apply Subtype.ext
    funext v
    apply propext
    cases v with
    | inl value => cases value; exact ⟨False.elim, block.property⟩
    | inr v => exact Iff.rfl

def sumNonrootSelectedLabels (selected : V → Prop) :
    LabelIso {v : Sum Unit V // (sumNonrootBlock selected).val v} {v : V // selected v} where
  forward v := match v with
    | ⟨.inl _, impossible⟩ => False.elim impossible
    | ⟨.inr v, member⟩ => ⟨v, member⟩
  backward v := ⟨.inr v.val, v.property⟩
  left_inverse v := by
    rcases v with ⟨v, member⟩
    cases v with
    | inl value => exact False.elim member
    | inr v => rfl
  right_inverse _ := rfl

def sumNonrootComplementLabels (selected : V → Prop) :
    LabelIso {v : Sum Unit V // ¬ (sumNonrootBlock selected).val v}
      (Sum Unit {v : V // ¬ selected v}) where
  forward v := match v with
    | ⟨.inl value, _⟩ => .inl value
    | ⟨.inr v, absent⟩ => .inr ⟨v, absent⟩
  backward v := match v with
    | .inl value => ⟨.inl value, fun impossible => impossible⟩
    | .inr v => ⟨.inr v.val, v.property⟩
  left_inverse v := by rcases v with ⟨v, absent⟩; cases v <;> rfl
  right_inverse v := by cases v <;> rfl

theorem sum_nonroot_selected_size (vertices : FiniteListing V) (selected : V → Prop) :
    (subtypeListing (sumListing unitListing vertices) (sumNonrootBlock selected).val).elements.length =
      (subtypeListing vertices selected).elements.length :=
  bijection_listing_length _ _ (sumNonrootSelectedLabels selected).forward
    (sumNonrootSelectedLabels selected).backward (sumNonrootSelectedLabels selected).left_inverse
    (sumNonrootSelectedLabels selected).right_inverse

theorem sum_nonroot_complement_size (vertices : FiniteListing V) (selected : V → Prop) :
    (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumNonrootBlock selected).val v)).elements.length =
      1 + (subtypeListing vertices (fun v => ¬ selected v)).elements.length := by
  have sizes := bijection_listing_length
    (subtypeListing (sumListing unitListing vertices) (fun v => ¬ (sumNonrootBlock selected).val v))
    (sumListing unitListing (subtypeListing vertices (fun v => ¬ selected v)))
    (sumNonrootComplementLabels selected).forward (sumNonrootComplementLabels selected).backward
    (sumNonrootComplementLabels selected).left_inverse (sumNonrootComplementLabels selected).right_inverse
  simpa only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
    List.length_nil] using sizes

theorem chain_marked_graph_sum_unit_subset_sum (vertices : FiniteListing V) :
    finiteCardinality (chain_marked_flat_graphs_finite (sumListing unitListing vertices) (Sum.inl ())) =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        (subtypeListing vertices selected).elements.length *
          MarkedRootedConeNumber (subtypeListing vertices selected).elements.length *
          UpConeLayerNumber (subtypeListing vertices (fun v => ¬ selected v)).elements.length)).sum := by
  rw [chain_marked_graph_nonroot_subset_sum]
  exact (weighted_sum_relabel (predicateListing vertices.elements vertices.complete)
    (nonrootBlockListing (sumListing unitListing vertices) (Sum.inl ())) (sumNonrootBlockLabels V)
    (fun selected => (subtypeListing vertices selected).elements.length *
      MarkedRootedConeNumber (subtypeListing vertices selected).elements.length *
      UpConeLayerNumber (subtypeListing vertices (fun v => ¬ selected v)).elements.length)
    (fun block => (subtypeListing (sumListing unitListing vertices) block.val).elements.length *
      MarkedRootedConeNumber (subtypeListing (sumListing unitListing vertices) block.val).elements.length *
      UpConeLayerNumber ((subtypeListing (sumListing unitListing vertices) (fun v => ¬ block.val v)).elements.length - 1))
    (by
      intro selected
      dsimp only [sumNonrootBlockLabels]
      rw [sum_nonroot_selected_size, sum_nonroot_complement_size, Nat.add_sub_cancel_left])).symm

theorem chain_marked_number_binomial_convolution (n : Nat) :
    ChainMarkedFlatNumber n =
      ((finListing (n + 1)).elements.map (fun i =>
        Binomial n i.val * (i.val * MarkedRootedConeNumber i.val) * UpConeLayerNumber (n - i.val))).sum := by
  have counted := chain_marked_graph_count_by_size (sumListing unitListing (finListing n)) (Sum.inl ())
  have size : (sumListing unitListing (finListing n)).elements.length - 1 = n := by
    simp only [sumListing, unitListing, List.length_append, List.length_map, List.length_cons,
      List.length_nil, fin_listing_length]
    omega
  rw [size] at counted
  refine counted.symm.trans ((chain_marked_graph_sum_unit_subset_sum (finListing n)).trans ?_)
  have terms : ∀ selected : Fin n → Prop,
      (subtypeListing (finListing n) selected).elements.length *
        MarkedRootedConeNumber (subtypeListing (finListing n) selected).elements.length *
        UpConeLayerNumber (subtypeListing (finListing n) (fun v => ¬ selected v)).elements.length =
      selectionSize (finListing n).elements selected * MarkedRootedConeNumber (selectionSize (finListing n).elements selected) *
        UpConeLayerNumber (n - selectionSize (finListing n).elements selected) := by
    intro selected
    have split := subset_and_complement_size (finListing n) selected
    have chosen := selection_size_listing (finListing n) selected
    have absent : (subtypeListing (finListing n) (fun v => ¬ selected v)).elements.length =
        n - selectionSize (finListing n).elements selected := by
      rw [fin_listing_length] at split
      omega
    rw [absent, chosen]
  have changed := congrArg List.sum (List.map_congr_left
    (l := (predicateListing (finListing n).elements (finListing n).complete).elements)
    (fun selected _ => terms selected))
  refine changed.trans ?_
  have grouped := subset_natural_size_sum (finListing n) (fun i =>
    i * MarkedRootedConeNumber i * UpConeLayerNumber (n - i))
  rw [fin_listing_length] at grouped
  exact grouped.trans (congrArg List.sum (List.map_congr_left (fun i _ => (Nat.mul_assoc _ _ _).symm)))

/-- Actual marked-family convolution. The marked cone, its chosen root,
the residual pointed partition and the UP-root top assembly have all
been counted through reversible finite-family decompositions. -/
theorem actual_marked_flat_series_product :
    actualMarkedFlatSeries = exponentialSeriesProduct actualMarkedConeSeries
      (exponentialSeriesCompose focusUpRootKernel pointedConeSeries) := by
  funext n
  unfold actualMarkedFlatSeries
  rw [chain_marked_number_binomial_convolution, ← sum_map_nat_cast]
  unfold exponentialSeriesProduct actualMarkedConeSeries
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [Int.natCast_mul, Int.natCast_mul, up_cone_layer_series_composition]

theorem actual_marked_flat_series_return_kernel :
    actualMarkedFlatSeries = exponentialSeriesProduct actualMarkedConeSeries
      (exponentialSeriesProduct
        (fun n => 2 * exponentialSeriesExp actualFlatTau n - exponentialSeriesOne n - actualFlatTau n)
        (exponentialSeriesExp actualFlatTau)) :=
  actual_marked_flat_series_product.trans (congrArg
    (exponentialSeriesProduct actualMarkedConeSeries) focus_up_root_kernel_substitution)

end ReducibleFlow.Formal

