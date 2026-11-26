module
public import MarkedSingleSourceCounts
public import IntegerTotalTagLookup

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem marked_single_source_count_formula (vertices : FiniteListing V)
    (d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    (MarkedSingleSourceCount (optionListing vertices) none d l e s o q : Int) =
      IntPrefixSum ((optionListing vertices).elements.length + 1) (fun m =>
        (MarkedDAGSourceSinkCount (optionListing vertices) none m l e o : Int) *
          (markedSourceCoverKernel (optionListing vertices).elements.length m e d s q : Int)) := by
  rw [marked_single_source_core_sum,
    marked_dag_source_sink_weighted_sum (optionListing vertices) none (fun m sinks indegree monopoly =>
      (markedSourceCoverKernel (optionListing vertices).elements.length m indegree d s q : Int) *
        (if sinks = l ∧ indegree = e ∧ monopoly = o then (1 : Int) else 0))]
  apply int_prefix_sum_congr
  intro m _
  calc
    _ = IntPrefixSum ((optionListing vertices).elements.length + 1) (fun sinks =>
        IntPrefixSum ((optionListing vertices).elements.length + 1) (fun indegree =>
          IntPrefixSum ((optionListing vertices).elements.length + 1) (fun monopoly =>
            if sinks = l ∧ indegree = e ∧ monopoly = o then
              (MarkedDAGSourceSinkCount (optionListing vertices) none m sinks indegree monopoly : Int) *
                (markedSourceCoverKernel (optionListing vertices).elements.length m indegree d s q : Int)
            else 0))) := by
      apply int_prefix_sum_congr
      intro sinks _
      apply int_prefix_sum_congr
      intro indegree _
      apply int_prefix_sum_congr
      intro monopoly _
      by_cases active : sinks = l ∧ indegree = e ∧ monopoly = o <;> simp [active]
    _ = _ := int_prefix_three_tag_total _ l e o _ (fun sinks indegree monopoly outside => by
      have zero := marked_dag_source_sink_count_above_bound (optionListing vertices) none
        m sinks indegree monopoly (by omega)
      rw [zero]
      simp only [Int.natCast_zero, Int.zero_mul])

theorem marked_single_source_number_formula (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool) :
    (MarkedSingleSourceNumber (n + 2) d l e s o q : Int) =
      IntPrefixSum (n + 2) (fun m => (MarkedDAGSourceSinkNumber (n + 1) m l e o : Int) *
        (markedSourceCoverKernel (n + 1) m e d s q : Int)) := by
  change (MarkedSingleSourceCount (optionListing (finListing n)) none d l e s o q : Int) = _
  rw [marked_single_source_count_formula, option_listing_size, fin_listing_length]
  apply int_prefix_sum_congr
  intro m _
  rfl

theorem marked_single_source_incompatible_monopoly (n d l e : Nat) (s : Bool) (o : Nat) (q : Bool)
    (incompatible : q ≠ (s && decide (d = 1))) :
    MarkedSingleSourceNumber n d l e s o q = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      have count := marked_single_source_number_formula n d l e s o q
      have kernelZero (m : Nat) : markedSourceCoverKernel (n + 1) m e d s q = 0 := by
        unfold markedSourceCoverKernel
        simp only [incompatible, false_and, if_false]
      simp only [kernelZero, Int.natCast_zero, Int.mul_zero] at count
      rw [int_prefix_sum_constant_zero] at count
      exact Int.ofNat_inj.mp count

theorem marked_single_source_mark_source_without_arrow (n d l o : Nat) (q : Bool) :
    MarkedSingleSourceNumber n d l 0 false o q = 0 := by
  cases n with
  | zero => rfl
  | succ n => cases n with
    | zero => rfl
    | succ n =>
      have count := marked_single_source_number_formula n d l 0 false o q
      have kernelZero (m : Nat) : markedSourceCoverKernel (n + 1) m 0 d false q = 0 := by
        simp [markedSourceCoverKernel]
      simp only [kernelZero, Int.natCast_zero, Int.mul_zero] at count
      rw [int_prefix_sum_constant_zero] at count
      exact Int.ofNat_inj.mp count

end ReducibleFlow.Formal

