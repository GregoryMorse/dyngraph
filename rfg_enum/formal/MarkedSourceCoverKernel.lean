module
public import MarkedCoverMonopoly
public import SingleSourceDegreeCounts

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

open Classical

theorem marked_degree_cover_count_guarded (vertices : FiniteListing V) (required : Option V → Prop)
    (d : Nat) (s : Bool) :
    finiteCardinality ⟨markedDegreeCoverListing vertices required d s⟩ =
      if (required none → s = true) ∧ bitValue s + selectionSize vertices.elements (fun v => required (some v)) ≤ d
      then Binomial (vertices.elements.length - selectionSize vertices.elements (fun v => required (some v)))
        ((d - bitValue s) - selectionSize vertices.elements (fun v => required (some v))) else 0 := by
  rw [marked_degree_cover_count]
  by_cases fed : required none → s = true
  · by_cases enough : bitValue s + selectionSize vertices.elements (fun v => required (some v)) ≤ d
    · have bound : bitValue s ≤ d := by omega
      have rest : selectionSize vertices.elements (fun v => required (some v)) ≤ d - bitValue s := by omega
      rw [if_pos ⟨fed, bound⟩, if_pos rest, if_pos ⟨fed, enough⟩]
    · have notEnough : ¬ ((required none → s = true) ∧ bitValue s +
          selectionSize vertices.elements (fun v => required (some v)) ≤ d) := fun all => enough all.2
      rw [if_neg notEnough]
      by_cases bound : bitValue s ≤ d
      · have rest : ¬ selectionSize vertices.elements (fun v => required (some v)) ≤ d - bitValue s := by omega
        rw [if_pos ⟨fed, bound⟩, if_neg rest]
      · have notAllowed : ¬ ((required none → s = true) ∧ bitValue s ≤ d) := fun all => bound all.2
        rw [if_neg notAllowed]
  · have noFirst : ¬ ((required none → s = true) ∧ bitValue s ≤ d) := fun all => fed all.1
    have noSecond : ¬ ((required none → s = true) ∧ bitValue s +
        selectionSize vertices.elements (fun v => required (some v)) ≤ d) := fun all => fed all.1
    rw [if_neg noFirst, if_neg noSecond]

def markedSourceCoverKernel (n m e d : Nat) (s q : Bool) : Nat :=
  if q = (s && decide (d = 1)) ∧ (e = 0 → s = true) ∧
      bitValue s + (m - (if e = 0 then 1 else 0)) ≤ d then
    Binomial ((n - 1) - (m - (if e = 0 then 1 else 0)))
      ((d - bitValue s) - (m - (if e = 0 then 1 else 0))) else 0

theorem marked_source_cover_count (vertices : FiniteListing V)
    (core : MarkedSinkDAG (Option V) none) (d : Nat) (s q : Bool) :
    finiteCardinality ⟨markedMonopolyDegreeCoverListing vertices (Source core.val.val) d s q⟩ =
      markedSourceCoverKernel (optionListing vertices).elements.length
        (selectionSize (optionListing vertices).elements (Source core.val.val))
        (graphInDegree (optionListing vertices) core.val.val none) d s q := by
  rw [marked_monopoly_degree_cover_count, marked_degree_cover_count_guarded]
  unfold markedSourceCoverKernel
  simp only [← graph_in_degree_zero_iff_source (optionListing vertices) core.val.val none,
    marked_dag_ordinary_sources vertices core.val.val, option_listing_size, Nat.add_sub_cancel]
  by_cases compatible : q = (s && decide (d = 1))
  · simp only [compatible, if_true, true_and]
  · simp only [compatible, if_false, false_and]

theorem marked_source_cover_indicator_sum (vertices : FiniteListing V)
    (core : MarkedSinkDAG (Option V) none) (d : Nat) (s q : Bool) :
    ((coverPredicateListing (optionListing vertices) (Source core.val.val)).elements.map (fun cover =>
      if selectionSize (optionListing vertices).elements cover.val = d ∧ decide (cover.val none) = s ∧
        decide (SelectedOnlyMark cover.val) = q then (1 : Int) else 0)).sum =
      (markedSourceCoverKernel (optionListing vertices).elements.length
        (selectionSize (optionListing vertices).elements (Source core.val.val))
        (graphInDegree (optionListing vertices) core.val.val none) d s q : Int) := by
  rw [marked_monopoly_degree_cover_indicator_count, marked_source_cover_count]

theorem marked_source_cover_kernel_source (n m d : Nat) (positive : 0 < m) (s q : Bool) :
    markedSourceCoverKernel n m 0 d s q =
      if q = (s && decide (d = 1)) ∧ s = true then sourceCoverDegreeKernel n m d else 0 := by
  unfold markedSourceCoverKernel
  simp only [if_true]
  by_cases flag : s = true
  · simp only [flag, bitValue, true_implies, true_and]
    have needed : 1 + (m - 1) = m := by omega
    have free : (n - 1) - (m - 1) = n - m := by omega
    have selected : (d - 1) - (m - 1) = d - m := by omega
    rw [needed, free, selected]
    unfold sourceCoverDegreeKernel
    by_cases compatible : q = (true && decide (d = 1)) <;>
      simp only [compatible, true_and, false_and, if_true, if_false]
  · simp [flag]

theorem marked_source_cover_kernel_optional (n m e d : Nat) (positive : 0 < e) (s q : Bool) :
    markedSourceCoverKernel n m e d s q =
      if q = (s && decide (d = 1)) ∧ m + bitValue s ≤ d then
        Binomial (n - 1 - m) (d - m - bitValue s) else 0 := by
  unfold markedSourceCoverKernel
  have nonzero : e ≠ 0 := by omega
  simp only [nonzero, if_false, false_implies, true_and, Nat.sub_zero]
  have commute : bitValue s + m ≤ d ↔ m + bitValue s ≤ d := by omega
  have selected : (d - bitValue s) - m = d - m - bitValue s := by omega
  simp only [commute, selected]

end ReducibleFlow.Formal

