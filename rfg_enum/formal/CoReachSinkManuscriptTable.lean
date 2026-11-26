module
public import CoReachSinkAssemblyTable
public import CoReachSinkSourceCount
public import SourceSinkBoundaries

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

theorem source_sink_number_co_reach_sum (n : Nat) :
    (SourceSinkNumber (n + 3) : Int) =
      2 * IntPrefixSum (n + 2) (fun k => (RegionCoReachSinkAssemblyNumber 1 (n + 1) k : Int)) := by
  let h : Fin (n + 2) := ⟨0, by omega⟩
  have nontrivial : ∃ v : Fin (n + 2), v ≠ h := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    intro same
    have values := congrArg Fin.val same
    change 1 = 0 at values
    omega
  have counted := fresh_source_sink_co_reach_sum (finListing (n + 2)) h nontrivial
  rw [fin_listing_length] at counted
  have size : n + 2 - 1 = n + 1 := by omega
  rw [size] at counted
  exact counted

theorem source_sink_number_region_formula (n : Nat) :
    SourceSinkNumber (n + 3) = 2 * StrongRootNumber (n + 2) := by
  let h : Fin (n + 2) := ⟨0, by omega⟩
  have nontrivial : ∃ v : Fin (n + 2), v ≠ h := by
    refine ⟨⟨1, by omega⟩, ?_⟩
    intro same
    have values := congrArg Fin.val same
    change 1 = 0 at values
    omega
  have counted := fresh_source_sink_graph_count (finListing (n + 2)) h nontrivial
  rw [strong_rooted_graph_count_by_size (finListing (n + 2)) h, fin_listing_length] at counted
  exact counted

/-- The sink recurrence, actual graph counts, and exceptional boundaries
are verified together; the finite block range loses no nonzero term. -/
theorem co_reach_sink_manuscript_table :
    RegionCoReachSinkAssemblyNumber 1 0 0 = 1 ∧
    (∀ n k, (RegionCoReachSinkAssemblyNumber 1 n k : Int) =
      (2 ^ n : Nat) * (RegionReachablePoolAssemblyNumber 1 n k : Int) -
        IntPrefixSum n (fun s => (Binomial n s : Int) *
          IntPrefixSum k (fun m => (RegionCoReachSinkAssemblyNumber 1 s m : Int) *
            (RegionReachablePoolAssemblyNumber (1 + s) (n - s) (k - m) : Int)))) ∧
    SourceSinkNumber 1 = 1 ∧ SourceSinkNumber 2 = 1 ∧
    (∀ n, (SourceSinkNumber (n + 3) : Int) =
      2 * IntPrefixSum (n + 2) (fun k => (RegionCoReachSinkAssemblyNumber 1 (n + 1) k : Int))) ∧
    (∀ n k, n < k → RegionCoReachSinkAssemblyNumber 1 n k = 0) :=
  ⟨region_co_reach_sink_number_empty 1, region_co_reach_sink_assembly_number_recurrence 1,
    source_sink_number_one, source_sink_number_two, source_sink_number_co_reach_sum,
    region_co_reach_sink_number_above_size 1⟩

end ReducibleFlow.Formal

