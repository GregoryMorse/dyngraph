module
public import RootedPointedSubsetFormula
public import SeparatedRootSubsetGrouping
public import PointedCoReachAssemblyTable

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

noncomputable def rootedPointedConvolution (n a : Nat) : Int :=
  (StrongRootNumber a : Int) * IntPrefixSum (n - a + 1)
    (fun k => (RegionCoReachPointedAssemblyNumber a (n - a) k : Int))

theorem rooted_pointed_root_block_numeric_term (vertices : FiniteListing V) (h : V)
    (block : UnrootedAnchorBlock V h) :
    rootedPointedSubsetWeight vertices h block =
      rootedPointedConvolution vertices.elements.length (subtypeListing vertices block.val).elements.length := by
  have split := subset_and_complement_size vertices block.val
  have complement : (subtypeListing vertices (fun v => ¬ block.val v)).elements.length =
      vertices.elements.length - (subtypeListing vertices block.val).elements.length := by omega
  unfold rootedPointedSubsetWeight
  rw [complement]
  rfl

theorem rooted_exit_binomial_convolution (vertices : FiniteListing V) (h exit : V)
    (different : h ≠ exit) :
    (simpleLabeledCount vertices (RootedExit h exit) : Int) =
      (StrongRootNumber vertices.elements.length : Int) +
        IntPrefixSum (vertices.elements.length - 1) (fun m =>
          (Binomial (vertices.elements.length - 2) m : Int) *
            rootedPointedConvolution vertices.elements.length (m + 1)) := by
  rw [rooted_exit_separated_root_block_sum vertices h exit]
  apply congrArg (fun count : Int => (StrongRootNumber vertices.elements.length : Int) + count)
  have normalized := congrArg List.sum (List.map_congr_left
    (l := (separatedAnchorBlockListing vertices h exit).elements)
    (fun block _ => rooted_pointed_root_block_numeric_term vertices h block.val))
  exact normalized.trans (separated_root_integer_size_sum vertices h exit different
    (rootedPointedConvolution vertices.elements.length))

theorem labeled_rooted_exit_table_formula {n : Nat} (h exit : Fin n) (different : h ≠ exit) :
    (simpleLabeledCount (finListing n) (RootedExit h exit) : Int) =
      (StrongRootNumber n : Int) + IntPrefixSum (n - 1) (fun m =>
        (Binomial (n - 2) m : Int) * (StrongRootNumber (m + 1) : Int) *
          IntPrefixSum (n - (m + 1) + 1) (fun k =>
            (RegionCoReachPointedAssemblyNumber (m + 1) (n - (m + 1)) k : Int))) := by
  have counted := rooted_exit_binomial_convolution (finListing n) h exit different
  rw [fin_listing_length] at counted
  exact counted.trans (congrArg (fun count : Int => (StrongRootNumber n : Int) + count)
    (int_prefix_sum_congr (n - 1) _ _ (by intro m _; exact (Int.mul_assoc _ _ _).symm)))

theorem labeled_rooted_exit_evaluator_formula {n : Nat} (h exit : Fin n) (different : h ≠ exit) :
    (simpleLabeledCount (finListing n) (RootedExit h exit) : Int) =
      (StrongRootNumber n : Int) + IntPrefixSum (n - 1) (fun m =>
        (Binomial (n - 2) m : Int) * (StrongRootNumber (m + 1) : Int) *
          IntPrefixSum (n - (m + 1) + 1) (fun k =>
            coReachPointedAssemblyTable (reachableAssemblyTable RegionAcyclicAssemblyNumber)
              (m + 1) (n - (m + 1)) k)) := by
  have counted := labeled_rooted_exit_table_formula h exit different
  simpa only [co_reach_pointed_assembly_table_exact] using counted

theorem labeled_rooted_exit_inner_tail_zero (n a k : Nat) (above : n - a < k) :
    RegionCoReachPointedAssemblyNumber a (n - a) k = 0 :=
  region_co_reach_pointed_number_above_size a (n - a) k above

theorem labeled_rooted_exit_fixed_inner_bound {n : Nat} (h exit : Fin n) (different : h ≠ exit) :
    (simpleLabeledCount (finListing n) (RootedExit h exit) : Int) =
      (StrongRootNumber n : Int) + IntPrefixSum (n - 1) (fun m =>
        (Binomial (n - 2) m : Int) * (StrongRootNumber (m + 1) : Int) *
          IntPrefixSum n (fun k => (RegionCoReachPointedAssemblyNumber (m + 1) (n - (m + 1)) k : Int))) := by
  rw [labeled_rooted_exit_table_formula h exit different]
  apply congrArg (fun count : Int => (StrongRootNumber n : Int) + count)
  apply int_prefix_sum_congr
  intro m bounded
  have truncated := int_prefix_sum_truncate
    (fun k => (RegionCoReachPointedAssemblyNumber (m + 1) (n - (m + 1)) k : Int))
    (n - (m + 1) + 1) n (by omega) (by
      intro k lower _
      rw [labeled_rooted_exit_inner_tail_zero n (m + 1) k (by omega)]
      rfl)
  rw [truncated]

end ReducibleFlow.Formal

