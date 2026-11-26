module
public import MarkedReturnBlockGrouping
public import MarkedReachableAssemblyTable
public import MarkedSubsetConvolution
public import TwoColorSubsetGrouping

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem strong_root_sum_unit_marked_formula (vertices : FiniteListing V) (nonempty : Nonempty V) :
    (StrongRootNumber (vertices.elements.length + 1) : Int) =
      ((predicateListing vertices.elements vertices.complete).elements.map (fun selected =>
        IntPrefixSum (vertices.elements.length + 1) (fun k =>
          MarkedReachableAssemblyNumber 1 (vertices.elements.length - selectionSize vertices.elements selected)
            (selectionSize vertices.elements selected) k) *
              (2 ^ (vertices.elements.length - selectionSize vertices.elements selected) : Nat))).sum := by
  let total := sumListing unitListing vertices
  have nontrivial : ∃ v : Sum Unit V, v ≠ .inl () := by
    obtain ⟨v⟩ := nonempty
    exact ⟨.inr v, by intro impossible; cases impossible⟩
  have actual := root_region_marked_color_return_sum total (.inl ()) nontrivial
  have totalSize : total.elements.length = vertices.elements.length + 1 := by
    simp only [total, sumListing, unitListing, List.length_append, List.length_map,
      List.length_cons, List.length_nil]
    omega
  rw [totalSize] at actual
  have transported := weighted_sum_relabel_integer (predicateListing vertices.elements vertices.complete)
    (subtypeListing (predicateListing total.elements total.complete) (fun marked => ¬ marked (.inl ())))
    (sumNonrootBlockLabels V)
    (fun selected => IntPrefixSum (vertices.elements.length + 1) (fun k =>
      MarkedReachableAssemblyNumber 1 (vertices.elements.length - selectionSize vertices.elements selected)
        (selectionSize vertices.elements selected) k) *
          (2 ^ (vertices.elements.length - selectionSize vertices.elements selected) : Nat))
    (fun marked => IntPrefixSum (vertices.elements.length + 1) (fun k =>
      MarkedReachableAssemblyNumber 1 ((splitComplementListing total marked.val).elements.length - 1)
        (splitSelectedListing total marked.val).elements.length k) *
          (2 ^ (vertices.elements.length + 1 - 1 - selectionSize total.elements marked.val) : Nat)) (by
      intro selected
      change _ = IntPrefixSum (vertices.elements.length + 1) (fun k =>
        MarkedReachableAssemblyNumber 1
          ((subtypeListing total (fun v => ¬ (sumNonrootBlock selected).val v)).elements.length - 1)
          (subtypeListing total (sumNonrootBlock selected).val).elements.length k) *
            (2 ^ (vertices.elements.length + 1 - 1 -
              selectionSize total.elements (sumNonrootBlock selected).val) : Nat)
      have chosen : selectionSize total.elements (sumNonrootBlock selected).val =
          selectionSize vertices.elements selected := by
        rw [← selection_size_listing, sum_nonroot_selected_size, selection_size_listing]
      have complement : (subtypeListing vertices (fun v => ¬ selected v)).elements.length =
          vertices.elements.length - selectionSize vertices.elements selected := by
        have split := subset_and_complement_size vertices selected
        rw [selection_size_listing] at split
        omega
      rw [sum_nonroot_complement_size, sum_nonroot_selected_size, complement,
        selection_size_listing, Nat.add_sub_cancel_left, Nat.add_sub_cancel, chosen])
  exact actual.trans transported.symm

theorem strong_root_marked_table_formula (n : Nat) (positive : 0 < n) :
    (StrongRootNumber (n + 1) : Int) =
      IntPrefixSum (n + 1) (fun marked => (Binomial n marked : Int) *
        (2 ^ (n - marked) : Nat) * IntPrefixSum (n + 1) (fun k =>
          MarkedReachableAssemblyNumber 1 (n - marked) marked k)) := by
  have actual := strong_root_sum_unit_marked_formula (finListing n)
    (⟨⟨0, positive⟩⟩ : Nonempty (Fin n))
  rw [fin_listing_length] at actual
  have grouped := subset_listing_integer_size_sum (finListing n) (fun marked =>
    IntPrefixSum (n + 1) (fun k => MarkedReachableAssemblyNumber 1 (n - marked) marked k) *
      (2 ^ (n - marked) : Nat))
  rw [fin_listing_length] at grouped
  refine actual.trans (grouped.trans ?_)
  apply int_prefix_sum_congr
  intro marked _
  ac_rfl

theorem strong_root_marked_table_formula_vertices (v : Nat) (size : 2 ≤ v) :
    (StrongRootNumber v : Int) =
      IntPrefixSum v (fun marked => (Binomial (v - 1) marked : Int) *
        (2 ^ (v - 1 - marked) : Nat) * IntPrefixSum v (fun k =>
          MarkedReachableAssemblyNumber 1 (v - 1 - marked) marked k)) := by
  have actual := strong_root_marked_table_formula (v - 1) (by omega)
  have count : v - 1 + 1 = v := by omega
  rw [count] at actual
  exact actual

theorem strong_root_marked_table_tail_zero (v marked k : Nat)
    (markedBound : marked ≤ v - 1) (tail : v ≤ k) (positive : 0 < v) :
    MarkedReachableAssemblyNumber 1 (v - 1 - marked) marked k = 0 := by
  apply marked_reachable_assembly_number_above_size
  omega

theorem strong_root_marked_table_evaluator_formula (v : Nat) (size : 2 ≤ v) :
    (StrongRootNumber v : Int) =
      IntPrefixSum v (fun marked => (Binomial (v - 1) marked : Int) *
        (2 ^ (v - 1 - marked) : Nat) * IntPrefixSum v (fun k =>
          markedReachableAssemblyTable RegionBlockNumber RegionAcyclicAssemblyNumber 1
            (v - 1 - marked) marked k)) := by
  have actual := strong_root_marked_table_formula_vertices v size
  simpa only [marked_reachable_assembly_table_exact] using actual

end ReducibleFlow.Formal

