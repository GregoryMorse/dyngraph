module

public import LNF.Reducible.InsertionCaptureOnce
import LNF.Reducible.UniqueBodyWork

public section

/-! Global d/md cost bounds for ALL accepting adopting TREE insertion
rehangs, including computed-headed/old-nonancestor targets. Also covers
actual recomputation rejection with no accepting-run assumption. Successful
record charges are bound to the SAME literal trace; raw seed scans remain2m.
Post-recomputation rejected headed-target repairs remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

private theorem rehang_attempt_work_of_unique (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (unique : (realRecordHeads
      (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1).Nodup) :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    (∀ node, bodyIncidence trace.2.1 node ≤ parentDepth current.jungle (some node)) ∧
      closureRecordWork (inDegree current) trace.2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices ∧
      closureRecordWork (fun _ => 1) trace.2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices := by
  dsimp only
  let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
  have bodies : ∀ head body, (some head, body) ∈ trace.2.1 →
      body.Nodup ∧ ∀ node, node ∈ body → current.jungle.Anc head node ∧ head ≠ node :=
    repairAttemptTrace_body_facts current registered state.headers _ _ _
  have degree : closureRecordWork (inDegree current) trace.2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices :=
    closureRecordWork_le_depth_weight current.jungle (inDegree current) trace.2.1 current.vertices registered unique
      (fun head body recorded => (bodies head body recorded).1)
      (fun head body recorded node included => (bodies head body recorded).2 node included |>.1)
  have pop : closureRecordWork (fun _ => 1) trace.2.1 ≤ closureRecordWork (inDegree current) trace.2.1 :=
    repairAttemptTrace_pop_work_le_degrees current valid registered state.headers _ _ _
  exact ⟨fun node => bodyIncidence_le_depth current.jungle trace.2.1 unique
    (fun head body recorded key included => (bodies head body recorded).2 key included |>.1) node,
    degree, Nat.le_trans pop degree⟩

theorem insertion_rehangRepair_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) (node : V) :
    bodyIncidence (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 node ≤ parentDepth current.jungle (some node) :=
  (rehang_attempt_work_of_unique old current valid oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    (insertion_rehangRepair_attempt_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success)).1 node

theorem insertion_rehangRepair_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    closureRecordWork (inDegree current) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices :=
  (rehang_attempt_work_of_unique old current valid oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    (insertion_rehangRepair_attempt_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success)).2.1

theorem insertion_rehangRepair_pop_work_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    closureRecordWork (fun _ => 1) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices :=
  (rehang_attempt_work_of_unique old current valid oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    (insertion_rehangRepair_attempt_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success)).2.2

theorem insertion_rehangRepair_adjacency_work_le (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1 ≤
      edgeCount current * (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  have seed := rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest
    moved (Or.inr ⟨target, subtree⟩) parents
  have body := insertion_rehangRepair_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success
  rw [Nat.mul_add, Nat.mul_two]
  omega

/-- Successful records use the actual chronological collector bodies;
clearing NONE records contribute zero to the SAME md budget. -/
theorem insertion_rehangRepair_record_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    closureRecordWork (inDegree current) result.overlay.records ≤ edgeCount current * jungleDepth current.jungle current.vertices := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  have fullRun : repairStages current registered state.headers candidates initial proper = some result.overlay := by
    rw [same]
    exact executed
  have records := repairAttemptTrace_success_records current registered state.headers candidates initial proper fullRun
  have liftOnly := clearing_records_lift_only old.jungle current.jungle state.headers strict old.vertices moved affected
  have zero : closureRecordWork (inDegree current) initial.records = 0 := by
    apply Nat.le_zero.mp
    calc
      closureRecordWork (inDegree current) initial.records ≤ vertexWeightSum (fun _ => 0) initial.records := by
        apply vertexWeightSum_mono
        intro record recorded
        rw [liftOnly record recorded]
        exact Nat.le_refl 0
      _ = 0 := vertexWeightSum_zero initial.records
  rw [← records]
  change vertexWeightSum _ (initial.records ++ _) ≤ _
  rw [vertexWeightSum_append]
  change closureRecordWork (inDegree current) initial.records + _ ≤ _
  rw [zero, Nat.zero_add]
  exact insertion_rehangRepair_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success

/-- Genuine early rejection supplies its own branch observation and full
failed-prefix d/md/pop/seed+body budgets. No graph insertion facts or
accepting whole-repair premise are needed in this source phase branch. -/
theorem rehang_recompute_rejected_work_bounds (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (target : V)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (recomputeRejected :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let recompute := recomputeCandidates current.jungle old.vertices moved affected
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      let proper := clearing_proper old.jungle current.jungle state.headers strict
        (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
        old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
      repairStages current registered state.headers recompute initial proper = none) :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    (∀ node, bodyIncidence trace.2.1 node ≤ parentDepth current.jungle (some node)) ∧
      closureRecordWork (inDegree current) trace.2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices ∧
      closureRecordWork (fun _ => 1) trace.2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices ∧
      degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1 ≤
        edgeCount current * (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  have unique := rehang_recompute_rejected_attempt_heads_nodup old current oldRegistered oldUnique registered
    state forest moved target subtree parents recomputeRejected
  have bounds := rehang_attempt_work_of_unique old current valid oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents unique
  have seed := rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents
  refine ⟨bounds.1, bounds.2.1, bounds.2.2, ?_⟩
  rw [Nat.mul_add, Nat.mul_two]
  omega

end LNF.Reducible
