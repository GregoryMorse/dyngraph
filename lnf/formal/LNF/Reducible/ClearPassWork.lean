module

public import LNF.CostSums
public import LNF.Reducible.HeaderWalkCosts

public section

/-! Source clearing-pass operational walk traces. Every selected point
gets the existing frozen clearLift walk, including its final stop. The
computed overlay is the unchanged actual clearPass/clearingOverlay result.
Source selection, changed writes and OLD-depth bounds are derived. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u}

@[expose] def clearWalkInspectionWork (walks : List (V × List V)) : Nat :=
  vertexWeightSum (fun walk => walk.2.length + 1) walks

variable [DecidableEq V]

/-- Literal clearPass positions, frozen old reads and actual writeLift
continuations. A bounded walk witness is not an input certificate. -/
inductive ClearPassWorkRun (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected : List V) :
    List V → Overlay V → Overlay V → List (V × List V) → Prop where
  | nil (overlay : Overlay V) : ClearPassWorkRun old new headers strict affected [] overlay overlay []
  | step (node : V) (rest : List V) (overlay : Overlay V) {result : Overlay V}
      {skipped : List V} {walks : List (V × List V)}
      (walk : ClearRun new headers affected node (headers node) (clearLift old new headers strict affected node) skipped)
      (tail : ClearPassWorkRun old new headers strict affected rest
        (writeLift old new headers strict affected overlay node) result walks) :
      ClearPassWorkRun old new headers strict affected (node :: rest) overlay result ((node, skipped) :: walks)

theorem clearPassWorkRun_result {old new : Jungle V} {headers : V → Option V}
    {strict : StrictHeaders old headers} {affected selected : List V} {initial result : Overlay V}
    {walks : List (V × List V)} (run : ClearPassWorkRun old new headers strict affected selected initial result walks) :
    result = clearPass old new headers strict affected selected initial := by
  induction run with
  | nil => rfl
  | step node rest overlay walk tail ih => rw [clearPass]; exact ih

/-- EVERY actual clearing execution generates its own operational trace. -/
theorem clearPass_has_work_trace (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (affected selected : List V) (initial : Overlay V) :
    ∃ walks, ClearPassWorkRun old new headers strict affected selected initial
      (clearPass old new headers strict affected selected initial) walks := by
  induction selected generalizing initial with
  | nil => exact ⟨[], ClearPassWorkRun.nil initial⟩
  | cons node rest ih =>
      obtain ⟨skipped, walk⟩ := clearClimb_run old new headers strict affected node (headers node)
      obtain ⟨walks, tail⟩ := ih (writeLift old new headers strict affected initial node)
      exact ⟨(node, skipped) :: walks, ClearPassWorkRun.step node rest initial walk tail⟩

/-- Visits preserve supplied source ordering and multiplicity, without deduplication. -/
theorem clearPassWorkRun_keys {old new : Jungle V} {headers : V → Option V}
    {strict : StrictHeaders old headers} {affected selected : List V} {initial result : Overlay V}
    {walks : List (V × List V)} (run : ClearPassWorkRun old new headers strict affected selected initial result walks) :
    walks.map Prod.fst = selected := by
  induction run with
  | nil => rfl
  | step node rest overlay walk tail ih => simp only [List.map_cons, ih]

/-- Each selected point's initial/final stop is retained in the walk charge. -/
theorem clearPassWorkRun_visits_le_inspections {old new : Jungle V} {headers : V → Option V}
    {strict : StrictHeaders old headers} {affected selected : List V} {initial result : Overlay V}
    {walks : List (V × List V)} (run : ClearPassWorkRun old new headers strict affected selected initial result walks) :
    selected.length ≤ clearWalkInspectionWork walks := by
  induction run with
  | nil => exact Nat.le_refl _
  | @step node rest overlay result skipped walks walk tail ih =>
      change rest.length + 1 ≤ skipped.length + 1 + clearWalkInspectionWork walks
      omega

theorem clearPassWorkRun_cost_le_old_depth_sum {old new : Jungle V} {headers : V → Option V}
    {strict : StrictHeaders old headers} {affected selected : List V} {initial result : Overlay V}
    {walks : List (V × List V)}
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (run : ClearPassWorkRun old new headers strict affected selected initial result walks) :
    clearWalkInspectionWork walks ≤ vertexWeightSum (fun node => parentDepth old (some node)) selected := by
  induction run with
  | nil => exact Nat.le_refl _
  | @step node rest overlay result skipped walks walk tail ih =>
      change skipped.length + 1 + clearWalkInspectionWork walks ≤
        parentDepth old (some node) + vertexWeightSum (fun key => parentDepth old (some key)) rest
      exact Nat.add_le_add (clearRun_from_source_old_inspections_bound old headers links walk) ih

theorem clearPassWorkRun_cost_le_selected_old_depth {old new : Jungle V} {headers : V → Option V}
    {strict : StrictHeaders old headers} {affected selected : List V} {initial result : Overlay V}
    {walks : List (V × List V)} (vertices : List V) (registered : ∀ node, node ∈ vertices)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (run : ClearPassWorkRun old new headers strict affected selected initial result walks) :
    clearWalkInspectionWork walks ≤ selected.length * jungleDepth old vertices := by
  calc
    clearWalkInspectionWork walks ≤ vertexWeightSum (fun node => parentDepth old (some node)) selected :=
      clearPassWorkRun_cost_le_old_depth_sum links run
    _ ≤ vertexWeightSum (fun _ => jungleDepth old vertices) selected := by
      apply vertexWeightSum_mono
      intro node _
      exact parentDepth_le_jungleDepth old vertices (registered node)
    _ = selected.length * jungleDepth old vertices := by
      simpa only [Nat.one_mul, vertexWeightSum_one] using
        vertexWeightSum_mul_right (fun _ : V => 1) (jungleDepth old vertices) selected

/-- Source moved-set visits followed by the genuine non-moved registry scan. -/
theorem clearingVertices_nodup (vertices moved affected : List V)
    (uniqueVertices : vertices.Nodup) (uniqueMoved : moved.Nodup) :
    (clearingVertices vertices moved affected).Nodup := by
  unfold clearingVertices
  by_cases empty : affected = []
  · simpa only [if_pos empty, List.append_nil] using uniqueMoved
  · simp only [if_neg empty]
    apply List.nodup_append.mpr
    refine ⟨uniqueMoved, uniqueVertices.filter _, ?_⟩
    intro node member other filtered same
    have outside := of_decide_eq_true (List.mem_filter.mp filtered).2
    subst other
    exact outside member

/-- The actual A-empty/global-scan branch derives the paper's n_A count. -/
theorem clearingVertices_length_le_nA (vertices moved affected : List V)
    (registered : ∀ node, node ∈ vertices) (uniqueVertices : vertices.Nodup) (uniqueMoved : moved.Nodup) :
    (clearingVertices vertices moved affected).length ≤ if affected = [] then moved.length else vertices.length := by
  by_cases empty : affected = []
  · simp only [clearingVertices, if_pos empty, List.append_nil, Nat.le_refl]
  · rw [if_neg empty]
    exact List.Nodup.length_le_of_subset (clearingVertices_nodup vertices moved affected uniqueVertices uniqueMoved)
      (fun node _ => registered node)

/-- The actual overlay's changed lift records do not exceed its source visits. -/
theorem clearingOverlay_write_count_le_selected (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (vertices moved affected : List V) :
    (clearingOverlay old new headers strict vertices moved affected).records.length ≤
      (clearingVertices vertices moved affected).length := by
  unfold clearingOverlay
  rw [clearPass_records]
  change (liftRecords old new headers strict affected (clearingVertices vertices moved affected)).length ≤ _
  unfold liftRecords
  rw [List.length_map]
  exact List.length_filter_le _ _

/-- The ACTUAL complete clearing caller computes the result and trace;
n_A and all old-depth bounds follow from source-selected sets. -/
theorem clearingOverlay_has_bounded_work_trace (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers)
    (links : ∀ node parent, headers node = some parent → old.Anc parent node ∧ parent ≠ node)
    (vertices moved affected : List V) (registered : ∀ node, node ∈ vertices)
    (uniqueVertices : vertices.Nodup) (uniqueMoved : moved.Nodup) :
    let nA := if affected = [] then moved.length else vertices.length
    ∃ walks, ClearPassWorkRun old new headers strict affected (clearingVertices vertices moved affected) emptyOverlay
        (clearingOverlay old new headers strict vertices moved affected) walks ∧
      clearWalkInspectionWork walks ≤ nA * jungleDepth old vertices ∧
      (clearingOverlay old new headers strict vertices moved affected).records.length ≤ nA := by
  dsimp only
  obtain ⟨walks, run⟩ := clearPass_has_work_trace old new headers strict affected (clearingVertices vertices moved affected) emptyOverlay
  have selected := clearingVertices_length_le_nA vertices moved affected registered uniqueVertices uniqueMoved
  exact ⟨walks, run,
    Nat.le_trans (clearPassWorkRun_cost_le_selected_old_depth vertices registered links run) (Nat.mul_le_mul_right _ selected),
    Nat.le_trans (clearingOverlay_write_count_le_selected old new headers strict vertices moved affected) selected⟩

end LNF.Reducible
