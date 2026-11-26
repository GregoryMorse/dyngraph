module
public import RobinsonStrongGraphCounts

@[expose] public section

/-! The entire actual root-SCC cardinality sum. The already proved whole
entry/exit assembly is reused with coincident physical endpoints. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem robinson_root_scc_tag_iff {h : V} (graph : GeneralCoreachableCfg V h) (v : V) :
    Reach graph.val h v ↔ SameSCC graph.val h v :=
  ⟨fun reached => ⟨reached, graph.property.2 v⟩, fun component => component.1⟩

def robinsonRootSubsetLabels (h : V) : LabelIso (GeneralEntryExitSubset h h) (GeneralRootContainingSubset h) where
  forward selected := ⟨selected.val, selected.property.1⟩
  backward selected := ⟨selected.val, selected.property, selected.property⟩
  left_inverse _ := Subtype.ext rfl
  right_inverse _ := Subtype.ext rfl

theorem robinson_root_scc_whole_subset_sum (vertices : FiniteListing V) (h : V) :
    GeneralRootedCfgNumber vertices.elements.length =
      ((generalRootContainingSubsetListing vertices h).elements.map (fun selected =>
        StrongSimpleNumber (subtypeListing vertices selected.val).elements.length *
          GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
            (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length)).sum := by
  have whole := general_entry_exit_whole_subset_sum vertices h h
  have terms :
      ((generalEntryExitSubsetListing vertices h h).elements.map (fun selected =>
        finiteCardinality ⟨generalEntryExitCfgListing (subtypeListing vertices selected.val)
          ⟨h, selected.property.1⟩ ⟨h, selected.property.2⟩⟩ *
          GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
            (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length)).sum =
      ((generalEntryExitSubsetListing vertices h h).elements.map (fun selected =>
        StrongSimpleNumber (subtypeListing vertices selected.val).elements.length *
          GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
            (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    rw [robinson_entry_exit_coincident_count (subtypeListing vertices selected.val) ⟨h, selected.property.1⟩,
      robinson_strong_graph_count_by_size (subtypeListing vertices selected.val)]
  have reindex := weighted_sum_relabel (generalEntryExitSubsetListing vertices h h)
    (generalRootContainingSubsetListing vertices h) (robinsonRootSubsetLabels h)
    (fun selected => StrongSimpleNumber (subtypeListing vertices selected.val).elements.length *
      GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
        (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length)
    (fun selected => StrongSimpleNumber (subtypeListing vertices selected.val).elements.length *
      GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
        (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length) (fun _ => rfl)
  exact whole.trans (terms.trans reindex)

theorem robinson_root_scc_whole_size_sum (vertices : FiniteListing V) (h : V) :
    (GeneralRootedCfgNumber vertices.elements.length : Int) =
      IntPrefixSum vertices.elements.length (fun m => (Binomial (vertices.elements.length - 1) m : Int) *
        ((GeneralPooledCfgNumber (m + 1) (vertices.elements.length - (m + 1)) : Int) *
          (StrongSimpleNumber (m + 1) : Int))) := by
  have counted := congrArg (fun n : Nat => (n : Int)) (robinson_root_scc_whole_subset_sum vertices h)
  rw [← sum_map_nat_cast] at counted
  let weight := fun k => (GeneralPooledCfgNumber k (vertices.elements.length - k) : Int) * (StrongSimpleNumber k : Int)
  have terms :
      ((generalRootContainingSubsetListing vertices h).elements.map (fun selected =>
        ((StrongSimpleNumber (subtypeListing vertices selected.val).elements.length *
          GeneralPooledCfgNumber (subtypeListing vertices selected.val).elements.length
            (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length : Nat) : Int))).sum =
      ((generalRootContainingSubsetListing vertices h).elements.map (fun selected =>
        weight (subtypeListing vertices selected.val).elements.length)).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro selected _
    have split := subset_and_complement_size vertices selected.val
    have complement : (subtypeListing vertices (fun v => ¬ selected.val v)).elements.length =
        vertices.elements.length - (subtypeListing vertices selected.val).elements.length := by omega
    rw [Int.natCast_mul, complement, Int.mul_comm]
  exact counted.trans (terms.trans (root_anchor_integer_size_sum vertices h weight))

end ReducibleFlow.Formal

