module

public import LNF.Reducible.CaptureOnce
import LNF.Reducible.RepairAttemptWork

public section

/-! Global d-incidence for actual, distinct capture attempts. This counts
chronological record occurrences and includes a failed final collector.
The initial nonback boundary is derived by operation-specific callers. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem bodyIncidence_le_depth (J : Jungle V) (records : List (Option V × List V))
    (unique : (realRecordHeads records).Nodup)
    (subtrees : ∀ head body, (some head, body) ∈ records → ∀ node, node ∈ body → J.Anc head node)
    (node : V) : bodyIncidence records node ≤ parentDepth J (some node) := by
  change (memberRecordHeads records node).length ≤ (parentChain J (some node)).length
  apply List.Nodup.length_le_of_subset (unique.sublist (memberRecordHeads_sublist records node))
  intro head included
  obtain ⟨body, recorded, member⟩ := memberRecordHeads_sound records node head included
  exact parentChain_complete J head node (subtrees head body recorded node member)

theorem closureRecordWork_le_depth_weight (J : Jungle V) (weight : V → Nat)
    (records : List (Option V × List V)) (vertices : List V)
    (registered : ∀ node, node ∈ vertices) (unique : (realRecordHeads records).Nodup)
    (uniqueBodies : ∀ head body, (some head, body) ∈ records → body.Nodup)
    (subtrees : ∀ head body, (some head, body) ∈ records → ∀ node, node ∈ body → J.Anc head node) :
    closureRecordWork weight records ≤ vertexWeightSum weight vertices * jungleDepth J vertices := by
  calc
    closureRecordWork weight records ≤ vertexWeightSum (fun node => weight node * bodyIncidence records node) vertices :=
      closureRecordWork_le_registry_incidence weight records vertices registered uniqueBodies
    _ ≤ vertexWeightSum (fun node => weight node * jungleDepth J vertices) vertices := by
      apply vertexWeightSum_mono
      intro node included
      exact Nat.mul_le_mul_left _ (Nat.le_trans (bodyIncidence_le_depth J records unique subtrees node)
        (parentDepth_le_jungleDepth J vertices included))
    _ = vertexWeightSum weight vertices * jungleDepth J vertices := vertexWeightSum_mul_right weight _ vertices

/-- Attempt headings, rather than the raw candidate sequence, are globally
unique. The rejected prefix participates in the same incidence budget. -/
theorem repairAttemptTrace_body_incidence_le_depth (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads))
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none) (node : V) :
    bodyIncidence (repairAttemptTrace I registered headers candidates overlay proper).2.1 node ≤
      parentDepth I.jungle (some node) := by
  have unique := repairAttemptTrace_lift_only_heads_nodup I valid registered headers candidates overlay proper entries liftOnly
  have bodies := repairAttemptTrace_body_facts I registered headers candidates overlay proper
  exact bodyIncidence_le_depth I.jungle _ unique
    (fun head body recorded key member => (bodies head body recorded).2 key member |>.1) node

theorem repairAttemptTrace_body_degree_le_depth_edges (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads))
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none) :
    closureRecordWork (inDegree I) (repairAttemptTrace I registered headers candidates overlay proper).2.1 ≤
      edgeCount I * jungleDepth I.jungle I.vertices := by
  have unique := repairAttemptTrace_lift_only_heads_nodup I valid registered headers candidates overlay proper entries liftOnly
  have bodies := repairAttemptTrace_body_facts I registered headers candidates overlay proper
  exact closureRecordWork_le_depth_weight I.jungle (inDegree I) _ I.vertices registered unique
    (fun head body recorded => (bodies head body recorded).1)
    (fun head body recorded key member => (bodies head body recorded).2 key member |>.1)

theorem repairAttemptTrace_pop_work_le_depth_edges (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads))
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none) :
    closureRecordWork (fun _ => 1) (repairAttemptTrace I registered headers candidates overlay proper).2.1 ≤
      edgeCount I * jungleDepth I.jungle I.vertices :=
  Nat.le_trans (repairAttemptTrace_pop_work_le_degrees I valid registered headers candidates overlay proper)
    (repairAttemptTrace_body_degree_le_depth_edges I valid registered headers candidates overlay proper entries liftOnly)

/-- Successful overlay records have the same md charge as the accounting
trace. Clearing NONE records contribute zero and no successful body is
silently reused at a later occurrence of its header. -/
theorem repairStages_lift_only_body_degree_le_depth_edges (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (entries : NonbackEntries I (effectiveHeaders headers overlay.heads))
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    closureRecordWork (inDegree I) result.records ≤ edgeCount I * jungleDepth I.jungle I.vertices := by
  have records := repairAttemptTrace_success_records I registered headers candidates overlay proper success
  have zero : closureRecordWork (inDegree I) overlay.records = 0 := by
    apply Nat.le_zero.mp
    calc
      closureRecordWork (inDegree I) overlay.records ≤ vertexWeightSum (fun _ => 0) overlay.records := by
        apply vertexWeightSum_mono
        intro record recorded
        rw [liftOnly record recorded]
        exact Nat.le_refl 0
      _ = 0 := vertexWeightSum_zero overlay.records
  rw [← records]
  change vertexWeightSum _ (overlay.records ++ _) ≤ _
  rw [vertexWeightSum_append]
  change closureRecordWork (inDegree I) overlay.records + _ ≤ _
  rw [zero, Nat.zero_add]
  exact repairAttemptTrace_body_degree_le_depth_edges I valid registered headers candidates overlay proper entries liftOnly

end LNF.Reducible
