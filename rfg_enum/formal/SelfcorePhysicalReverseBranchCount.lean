module
public import SelfcoreIndependentOneChildFrame
public import RetainedForestSieve
public import WeightedSelectionSieve

@[expose] public section

/-! Whole physical reverse branch: all assignments with the literal current
histogram, followed by all covered optional/mandatory exit matrices. The
exact source guard filters the branch; no finite data is used. -/
namespace ReducibleFlow.Formal
universe u v w
variable {D : Type u} {C : Type v} {T : Type w}
open Classical

public theorem sameHistogram (rows : FiniteListing C) (parts : Nat) (reference : C → Fin parts)
    (assignment : ColorPopulationAssignment rows reference) :
    selfcorePhysicalHistogram rows parts assignment.val=selfcorePhysicalHistogram rows parts reference := by
  apply congrArg (fun f => List.map f (finListing parts).elements)
  funext i
  exact (assignment.property i).symm

noncomputable def selfcorePhysicalReverseBranchListing (descendants : FiniteListing D) (current : FiniteListing C)
    (targets : FiniteListing T) (d : Nat) (oldAssignment : D → Fin (d+1)) (reference : C → Fin (d+1)) :=
  sigmaListing (colorPopulationAssignmentListing current (finListing (d+1)) reference) (fun assignment =>
    exitLiftEdgesListing targets (sumListing descendants current)
      (fun a => ¬ (Sum.elim oldAssignment assignment.val a).val<d))

public theorem fiberCount (descendants : FiniteListing D) (current : FiniteListing C)
    (targets : FiniteListing T) (d : Nat) (oldAssignment : D → Fin (d+1)) (reference : C → Fin (d+1))
    (assignment : ColorPopulationAssignment current reference) :
    (finiteCardinality ⟨exitLiftEdgesListing targets (sumListing descendants current)
      (fun a => ¬ (Sum.elim oldAssignment assignment.val a).val<d)⟩ : Int)=
      standaloneValidHeaderSelfcoreLift targets.elements.length
        ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast.sum+current.elements.length-
          (selfcorePhysicalHistogram current (d+1) reference).getLastD 0)
        ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).getLastD 0+
          (selfcorePhysicalHistogram current (d+1) reference).getLastD 0) := by
  have populations := selfcore_physical_histogram_actual_reverse_optional_mandatory_update descendants current d oldAssignment assignment.val
  rw [sameHistogram current (d+1) reference assignment] at populations
  have mandatory : (fun a : Sum D C => ¬ (Sum.elim oldAssignment assignment.val a).val<d)=
      (fun a => (Sum.elim oldAssignment assignment.val a).val=d) := by
    funext a
    apply propext
    have bound := (Sum.elim oldAssignment assignment.val a).isLt
    omega
  have mandatoryCount := congrArg (selectionSize (sumListing descendants current).elements) mandatory
  have count := tower_exit_placement_scalar_formula targets (sumListing descendants current)
    (fun a => (Sum.elim oldAssignment assignment.val a).val<d)
  rw [standalone_cfg_prefix_as_range,selection_size_listing,selection_size_listing,mandatoryCount,populations.1,populations.2] at count
  exact count

theorem selfcore_physical_reverse_WHOLE_histogram_assignment_matrix_branch_count
    (descendants : FiniteListing D) (current : FiniteListing C) (targets : FiniteListing T)
    (d : Nat) (oldAssignment : D → Fin (d+1)) (reference : C → Fin (d+1)) :
    (finiteCardinality ⟨selfcorePhysicalReverseBranchListing descendants current targets d oldAssignment reference⟩ : Int)=
      (standaloneValidHeaderSelfcoreHistWeight current.elements.length (selfcorePhysicalHistogram current (d+1) reference) : Int)*
      standaloneValidHeaderSelfcoreLift targets.elements.length
        ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast.sum+current.elements.length-
          (selfcorePhysicalHistogram current (d+1) reference).getLastD 0)
        ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).getLastD 0+
          (selfcorePhysicalHistogram current (d+1) reference).getLastD 0) := by
  let assignments := colorPopulationAssignmentListing current (finListing (d+1)) reference
  let matrices := fun assignment : ColorPopulationAssignment current reference => exitLiftEdgesListing targets (sumListing descendants current)
    (fun a => ¬ (Sum.elim oldAssignment assignment.val a).val<d)
  have summed := weighted_sigma_sum_integer assignments matrices (fun _ => (1 : Int))
  rw [finite_listing_ones_integer] at summed
  simp only [finite_listing_ones_integer] at summed
  have counts : assignments.elements.map (fun assignment => (finiteCardinality ⟨matrices assignment⟩ : Int))=
      assignments.elements.map (fun _ => standaloneValidHeaderSelfcoreLift targets.elements.length
        ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast.sum+current.elements.length-
          (selfcorePhysicalHistogram current (d+1) reference).getLastD 0)
        ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).getLastD 0+
          (selfcorePhysicalHistogram current (d+1) reference).getLastD 0)) := by
    apply List.map_congr_left
    intro assignment _
    exact fiberCount descendants current targets d oldAssignment reference assignment
  rw [counts,finite_listing_constant_integer] at summed
  rw [summed,cardinality_from_listing _ assignments,
    selfcore_physical_histogram_WHOLE_assignment_fiber_actual_weight]
  exact Int.mul_comm _ _

noncomputable def selfcorePhysicalGuardedReverseBranchListing (descendants : FiniteListing D) (current : FiniteListing C)
    (targets : FiniteListing T) (d : Nat) (oldAssignment : D → Fin (d+1)) (reference : C → Fin (d+1))
    (previous : List (List Nat × Nat)) :=
  subtypeListing (selfcorePhysicalReverseBranchListing descendants current targets d oldAssignment reference)
    (fun choice => standaloneValidHeaderSelfcoreReverseGuard previous
      (selectionSize (sumListing descendants current).elements (fun a => (Sum.elim oldAssignment choice.fst.val a).val<d))=true)

theorem selfcore_physical_reverse_WHOLE_guarded_branch_actual_count
    (descendants : FiniteListing D) (current : FiniteListing C) (targets : FiniteListing T)
    (d : Nat) (oldAssignment : D → Fin (d+1)) (reference : C → Fin (d+1))
    (previous : List (List Nat × Nat)) :
    (finiteCardinality ⟨selfcorePhysicalGuardedReverseBranchListing descendants current targets d oldAssignment reference previous⟩ : Int)=
      if standaloneValidHeaderSelfcoreReverseGuard previous
        ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast.sum+current.elements.length-
          (selfcorePhysicalHistogram current (d+1) reference).getLastD 0)=true then
        (standaloneValidHeaderSelfcoreHistWeight current.elements.length (selfcorePhysicalHistogram current (d+1) reference) : Int)*
          standaloneValidHeaderSelfcoreLift targets.elements.length
            ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast.sum+current.elements.length-
              (selfcorePhysicalHistogram current (d+1) reference).getLastD 0)
            ((selfcorePhysicalHistogram descendants (d+1) oldAssignment).getLastD 0+
              (selfcorePhysicalHistogram current (d+1) reference).getLastD 0)
      else 0 := by
  let branch := selfcorePhysicalReverseBranchListing descendants current targets d oldAssignment reference
  let optional := (selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast.sum+current.elements.length-
    (selfcorePhysicalHistogram current (d+1) reference).getLastD 0
  have predicate : (fun choice => standaloneValidHeaderSelfcoreReverseGuard previous
      (selectionSize (sumListing descendants current).elements (fun a => (Sum.elim oldAssignment choice.fst.val a).val<d))=true)=
      (fun _ : Sigma (fun assignment : ColorPopulationAssignment current reference =>
        ExitLiftEdges T (Sum D C) (fun a => ¬ (Sum.elim oldAssignment assignment.val a).val<d)) =>
          standaloneValidHeaderSelfcoreReverseGuard previous optional=true) := by
    funext choice
    have populations := selfcore_physical_histogram_actual_reverse_optional_mandatory_update descendants current d oldAssignment choice.fst.val
    rw [sameHistogram current (d+1) reference choice.fst] at populations
    rw [populations.1]
  have size := selection_size_listing branch (fun choice => standaloneValidHeaderSelfcoreReverseGuard previous
      (selectionSize (sumListing descendants current).elements (fun a => (Sum.elim oldAssignment choice.fst.val a).val<d))=true)
  have observed := congrArg (selectionSize branch.elements) predicate
  rw [cardinality_from_listing _ (selfcorePhysicalGuardedReverseBranchListing descendants current targets d oldAssignment reference previous)]
  unfold selfcorePhysicalGuardedReverseBranchListing
  rw [size,observed]
  by_cases accepted : standaloneValidHeaderSelfcoreReverseGuard previous optional=true
  · rw [ite_eq_left accepted]
    have count := selfcore_physical_reverse_WHOLE_histogram_assignment_matrix_branch_count descendants current targets d oldAssignment reference
    rw [cardinality_from_listing _ branch] at count
    have unchanged : List.filter (fun _ => true) branch.elements=branch.elements := by
      induction branch.elements with
      | nil => rfl
      | cons first rest ih => simp [ih]
    simpa [selectionSize,accepted,unchanged] using count
  · rw [ite_eq_right accepted]
    simp [selectionSize,accepted]

theorem selfcore_physical_reverse_ALL_assignments_next_boundary_exact
    (descendants : FiniteListing D) (current : FiniteListing C)
    (d : Nat) (oldAssignment : D → Fin (d+1)) (reference : C → Fin (d+1))
    (assignment : ColorPopulationAssignment current reference) :
    (selfcorePhysicalHistogram (sumListing descendants current) (d+1) (Sum.elim oldAssignment assignment.val)).dropLast=
      List.zipWith (·+·) (selfcorePhysicalHistogram descendants (d+1) oldAssignment).dropLast
        (selfcorePhysicalHistogram current (d+1) reference).dropLast := by
  rw [selfcore_physical_histogram_reverse_lower_current_descendant_update,sameHistogram current (d+1) reference assignment]

end ReducibleFlow.Formal

