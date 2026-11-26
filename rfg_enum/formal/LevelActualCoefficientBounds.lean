module
public import LevelRefinedSourceArithmeticWeights

@[expose] public section

/-! Actual coefficient bounds and complete histogram support for EVERY
finite loopless input. No prefix of parent sizes is used as a proof. -/
namespace ReducibleFlow.Formal

universe u
variable {V : Type u}

theorem level_selection_nonpoint_size (listing : FiniteListing V) (point : V) :
    selectionSize listing.elements (fun vertex => vertex ≠ point) = listing.elements.length - 1 := by
  have single := selection_size_at_point listing point (fun _ => True)
  have count : selectionSize listing.elements (fun vertex => vertex = point) = 1 := by
    simpa only [and_true, decide_true, bitValue] using single
  have split := selection_size_complement listing.elements (fun vertex => vertex = point)
  rw [count] at split
  change selectionSize listing.elements (fun vertex => vertex ≠ point) + 1 = listing.elements.length at split
  omega

theorem level_selection_excludes_point_bound (listing : FiniteListing V) (point : V) (selected : V → Prop)
    (excludes : ∀ vertex, selected vertex → vertex ≠ point) :
    selectionSize listing.elements selected ≤ listing.elements.length - 1 := by
  have bound := selection_size_monotone listing.elements selected (fun vertex => vertex ≠ point) excludes
  rw [level_selection_nonpoint_size listing point] at bound
  exact bound

theorem level_loopless_full_degree_bound (listing : FiniteListing V) (E : V → V → Prop)
    (loopless : Loopless E) (point : V) :
    bipartiteOutDegree listing E point ≤ listing.elements.length - 1 := by
  apply level_selection_excludes_point_bound listing point (E point)
  intro vertex edge same
  exact loopless point (same ▸ edge)

theorem level_loopless_nonreturn_degree_bound (listing : FiniteListing V) (E : V → V → Prop)
    (loopless : Loopless E) (ret : Option V) (point : V) :
    levelActualNonReturnDegree listing E ret point ≤ listing.elements.length - 1 := by
  have full := level_loopless_full_degree_bound listing E loopless point
  have split := level_actual_out_degree_split listing E ret point
  omega

theorem level_loopless_return_indegree_bound (listing : FiniteListing V) (E : V → V → Prop)
    (loopless : Loopless E) (ret : Option V) :
    levelActualReturnInDegree listing E ret ≤ listing.elements.length - 1 := by
  cases ret with
  | none => exact Nat.zero_le _
  | some r =>
      apply level_selection_excludes_point_bound listing r (fun vertex => E vertex r)
      intro vertex edge same
      exact loopless r (same ▸ edge)

theorem level_actual_child_histogram_bound (listing : FiniteListing V) (E : V → V → Prop)
    (ret : Option V) (children : V → Prop) (tag : Nat × Bool) :
    levelActualChildKeyHistogram listing E ret children tag ≤ selectionSize listing.elements children :=
  selection_size_monotone listing.elements _ children (fun _ chosen => chosen.1)

theorem level_loopless_child_histogram_support (listing : FiniteListing V) (E : V → V → Prop)
    (loopless : Loopless E) (ret : Option V) (children : V → Prop) (tag : Nat × Bool)
    (outside : listing.elements.length - 1 < tag.1) :
    levelActualChildKeyHistogram listing E ret children tag = 0 := by
  apply (selection_size_zero_iff_absent listing _).mpr
  intro vertex chosen
  have bound := level_loopless_nonreturn_degree_bound listing E loopless ret vertex
  have degree := congrArg Prod.fst chosen.2
  change levelActualNonReturnDegree listing E ret vertex = tag.1 at degree
  rw [degree] at bound
  omega

end ReducibleFlow.Formal

