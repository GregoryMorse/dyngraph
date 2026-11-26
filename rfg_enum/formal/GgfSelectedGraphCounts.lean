module
public import GgfInvariantCutCounts
public import TwoColorSubsetGrouping
public import IntegerSums

@[expose] public section

/-! The complete labeled graph-with-cut population, including every
selected subset. Size grouping uses the genuine finite-subset binomial
count, rather than treating the source's choose factor as an assumption. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

noncomputable def ggfFreeCrossListing (left : FiniteListing V) (right : FiniteListing W) :
    FiniteListing (V → W → Prop) :=
  let pairs := productListing left right
  listingViaLabels ({
    forward := fun edges => fun pair : V × W => edges pair.fst pair.snd
    backward := fun bits => fun a b => bits (a, b)
    left_inverse := fun _ => rfl
    right_inverse := fun _ => rfl } : LabelIso (V → W → Prop) (V × W → Prop))
    (predicateListing pairs.elements pairs.complete)

theorem ggf_free_cross_matrix_count (left : FiniteListing V) (right : FiniteListing W) :
    (ggfFreeCrossListing left right).elements.length = 2 ^ (left.elements.length * right.elements.length) := by
  let pairs := productListing left right
  have same : (ggfFreeCrossListing left right).elements.length =
      (predicateListing pairs.elements pairs.complete).elements.length := by
    exact bijection_listing_length _ _
      (fun edges pair => edges pair.fst pair.snd) (fun bits a b => bits (a, b))
      (fun _ => rfl) (fun _ => rfl)
  have bits := cardinality_predicates pairs ⟨predicateListing pairs.elements pairs.complete⟩
  rw [cardinality_from_listing _ (predicateListing pairs.elements pairs.complete)] at bits
  exact same.trans (bits.trans (congrArg (fun n => 2 ^ n) (listProduct_length left.elements right.elements)))

noncomputable def ggfCutDataListing (vertices : FiniteListing V) (selected : V → Prop) leftFamily rightFamily :
    FiniteListing (GgfCutData selected leftFamily rightFamily) :=
  productListing (rootedGraphFamilyListing (subtypeListing vertices selected) leftFamily)
    (productListing (rootedGraphFamilyListing (subtypeListing vertices (fun v => ¬ selected v)) rightFamily)
      (ggfFreeCrossListing (subtypeListing vertices selected) (subtypeListing vertices (fun v => ¬ selected v))))

theorem ggf_cut_whole_graph_count (vertices : FiniteListing V) (selected : V → Prop) leftFamily rightFamily :
    (rootedGraphFamilyListing vertices (GgfCutFamily selected leftFamily rightFamily)).elements.length =
      (rootedGraphFamilyListing (subtypeListing vertices selected) leftFamily).elements.length *
      (rootedGraphFamilyListing (subtypeListing vertices (fun v => ¬ selected v)) rightFamily).elements.length *
      2 ^ ((subtypeListing vertices selected).elements.length *
        (subtypeListing vertices (fun v => ¬ selected v)).elements.length) := by
  have counted := bijection_listing_length
    (rootedGraphFamilyListing vertices (GgfCutFamily selected leftFamily rightFamily))
    (ggfCutDataListing vertices selected leftFamily rightFamily)
    ggfCutSplit ggfCutJoin ggf_cut_join_split ggf_cut_split_join
  refine counted.trans ?_
  change (listProduct _ (listProduct _ _)).length = _
  rw [listProduct_length, listProduct_length]
  have cross := ggf_free_cross_matrix_count (subtypeListing vertices selected)
    (subtypeListing vertices (fun v => ¬ selected v))
  rw [cross, Nat.mul_assoc]

abbrev GgfSelectedGraph
    (leftFamily : ∀ selected : V → Prop, ({v // selected v} → {v // selected v} → Prop) → Prop)
    (rightFamily : ∀ selected : V → Prop, ({v // ¬ selected v} → {v // ¬ selected v} → Prop) → Prop) :=
  Sigma (fun selected : V → Prop => GgfCutGraph selected (leftFamily selected) (rightFamily selected))

noncomputable def ggfSelectedGraphListing (vertices : FiniteListing V)
    (leftFamily : ∀ selected : V → Prop, ({v // selected v} → {v // selected v} → Prop) → Prop)
    (rightFamily : ∀ selected : V → Prop, ({v // ¬ selected v} → {v // ¬ selected v} → Prop) → Prop) :
    FiniteListing (GgfSelectedGraph leftFamily rightFamily) :=
  sigmaListing (predicateListing vertices.elements vertices.complete) (fun selected =>
    rootedGraphFamilyListing vertices (GgfCutFamily selected (leftFamily selected) (rightFamily selected)))

theorem ggf_selected_whole_graph_sum (vertices : FiniteListing V) leftFamily rightFamily :
    (ggfSelectedGraphListing vertices leftFamily rightFamily).elements.length =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        (rootedGraphFamilyListing (subtypeListing vertices selected) (leftFamily selected)).elements.length *
        (rootedGraphFamilyListing (subtypeListing vertices (fun v => ¬ selected v)) (rightFamily selected)).elements.length *
        2 ^ ((subtypeListing vertices selected).elements.length *
          (subtypeListing vertices (fun v => ¬ selected v)).elements.length))).sum := by
  change (listSigma _ _).length = _
  rw [listSigma_length]
  apply congrArg List.sum
  exact List.map_congr_left (fun selected _ => ggf_cut_whole_graph_count vertices selected _ _)

theorem ggf_selected_whole_binomial_sum (vertices : FiniteListing V) leftFamily rightFamily
    (leftCount rightCount : Nat → Nat)
    (leftModel : ∀ selected : V → Prop,
      (rootedGraphFamilyListing (subtypeListing vertices selected) (leftFamily selected)).elements.length =
        leftCount (subtypeListing vertices selected).elements.length)
    (rightModel : ∀ selected : V → Prop,
      (rootedGraphFamilyListing (subtypeListing vertices (fun v => ¬ selected v)) (rightFamily selected)).elements.length =
        rightCount (subtypeListing vertices (fun v => ¬ selected v)).elements.length) :
    ((ggfSelectedGraphListing vertices leftFamily rightFamily).elements.length : Int) =
      IntPrefixSum (vertices.elements.length + 1) (fun i => (Binomial vertices.elements.length i : Int) *
        (leftCount i * rightCount (vertices.elements.length - i) *
          2 ^ (i * (vertices.elements.length - i)) : Nat)) := by
  rw [ggf_selected_whole_graph_sum, ← sum_map_nat_cast]
  have grouped := subset_listing_integer_size_sum vertices (fun i =>
    (leftCount i * rightCount (vertices.elements.length - i) *
      2 ^ (i * (vertices.elements.length - i)) : Nat))
  refine (congrArg List.sum (List.map_congr_left (fun selected _ => ?_))).trans grouped
  rw [leftModel selected, rightModel selected]
  have total := subset_and_complement_size vertices selected
  have complement : (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
      vertices.elements.length - (subtypeListing vertices selected).elements.length := by omega
  rw [complement, selection_size_listing]

end ReducibleFlow.Formal

