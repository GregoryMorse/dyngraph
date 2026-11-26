module
public import GeneralRootReachableCounts
public import RootAnchorSubsetGrouping

@[expose] public section

/-! The entire unrestricted reachable-set sum grouped by actual subset
size. Its binomial coefficient counts the non-entry labels chosen. -/
namespace ReducibleFlow.Formal

universe u w
variable {V : Type u} {W : Type w}

def transportGeneralRootedCfg {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h = j)
    (graph : GeneralRootedCfg V h) : GeneralRootedCfg W j := by
  have valid := (oeis_baseline_simple_rooted_isomorphism_iff (transportedRelationIso labels graph.val)).mp graph.property
  change oeisBaselineSimpleRooted (transportedRelation labels graph.val) (labels.forward h) at valid
  rw [roots] at valid
  exact ⟨transportedRelation labels graph.val, valid⟩

theorem general_rooted_cfg_count_relabel (source : FiniteListing V) (target : FiniteListing W)
    {h : V} {j : W} (labels : LabelIso V W) (roots : labels.forward h = j) :
    finiteCardinality ⟨generalRootedCfgListing source h⟩ = finiteCardinality ⟨generalRootedCfgListing target j⟩ :=
  cardinality_bijection _ _ (transportGeneralRootedCfg labels roots)
    (transportGeneralRootedCfg labels.symm (label_iso_backward_root labels roots))
    (fun graph => Subtype.ext (transported_relation_roundtrip labels graph.val))
    (fun graph => Subtype.ext (transported_relation_roundtrip labels.symm graph.val))

noncomputable def GeneralRootedCfgNumber : Nat → Nat
  | 0 => 1
  | n + 1 => finiteCardinality ⟨generalRootedCfgListing (finListing (n + 1)) ⟨0, Nat.zero_lt_succ n⟩⟩

theorem general_rooted_cfg_count_by_size (vertices : FiniteListing V) (h : V) :
    finiteCardinality ⟨generalRootedCfgListing vertices h⟩ = GeneralRootedCfgNumber vertices.elements.length := by
  have positive := finite_listing_positive vertices h
  cases size : vertices.elements.length with
  | zero => omega
  | succ n =>
    have sizes : vertices.elements.length = (finListing (n + 1)).elements.length :=
      size.trans (fin_listing_length _).symm
    exact general_rooted_cfg_count_relabel vertices (finListing (n + 1))
      (equalSizeRootedLabelIso vertices (finListing (n + 1)) sizes h ⟨0, Nat.zero_lt_succ n⟩)
      (equal_size_rooted_labels vertices (finListing (n + 1)) sizes)

theorem general_root_reachable_whole_size_sum (vertices : FiniteListing V) (h : V) :
    (2 ^ (vertices.elements.length * (vertices.elements.length - 1)) : Nat) =
      IntPrefixSum vertices.elements.length (fun m =>
        (Binomial (vertices.elements.length - 1) m : Int) *
          ((GeneralRootedCfgNumber (m + 1) : Int) *
            (2 ^ ((vertices.elements.length - (m + 1)) * (vertices.elements.length - 1)) : Nat))) := by
  have counted := congrArg (fun n : Nat => (n : Int)) (general_root_reachable_whole_subset_sum vertices h)
  rw [← sum_map_nat_cast] at counted
  let weight := fun k => (GeneralRootedCfgNumber k : Int) *
    (2 ^ ((vertices.elements.length - k) * (vertices.elements.length - 1)) : Nat)
  have terms :
      ((generalRootContainingSubsetListing vertices h).elements.map (fun selected =>
        ((finiteCardinality ⟨generalRootedCfgListing (subtypeListing vertices selected.val) ⟨h, selected.property⟩⟩ *
          2 ^ ((subtypeListing vertices (fun v => ¬ selected.val v)).elements.length * (vertices.elements.length - 1)) : Nat) : Int))).sum =
      ((generalRootContainingSubsetListing vertices h).elements.map (fun selected =>
        weight (subtypeListing vertices selected.val).elements.length)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have split := subset_and_complement_size vertices selected.val
    have complement : (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length =
        vertices.elements.length - (subtypeListing vertices selected.val).elements.length := by omega
    rw [Int.natCast_mul, general_rooted_cfg_count_by_size, complement]
  have grouped := root_anchor_integer_size_sum vertices h weight
  exact counted.trans (terms.trans grouped)

end ReducibleFlow.Formal

