module

public import LNF.Reducible.InsertionCaptureAll
import LNF.Reducible.UniqueBodyWork

public section

/-! All-outcome TREE insertion cost multiplicities. Distinct ACTUAL
attempt headings give global d incidence and md body-degree/pop charges,
including failed prefixes after completed recomputation. Raw seed scans
still count both phases. The successful stage record bridge and NONE
initial clearing bind the same md charge to actual committed records. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

private theorem insertion_all_trace_work (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    (∀ node, bodyIncidence trace.2.1 node ≤ parentDepth current.jungle (some node)) ∧
      closureRecordWork (inDegree current) trace.2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices ∧
      closureRecordWork (fun _ => 1) trace.2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices := by
  dsimp only
  let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
  have unique := insertion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single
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

theorem insertion_rehangAttemptTrace_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 (node : V) :
    bodyIncidence (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 node ≤ parentDepth current.jungle (some node) :=
  (insertion_all_trace_work old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single).1 node

theorem insertion_rehangAttemptTrace_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    closureRecordWork (inDegree current) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices :=
  (insertion_all_trace_work old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single).2.1

theorem insertion_rehangAttemptTrace_pop_work_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    closureRecordWork (fun _ => 1) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 ≤ edgeCount current * jungleDepth current.jungle current.vertices :=
  (insertion_all_trace_work old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single).2.2

/-- Failed last attempts count too. This <=n bound concerns ACTUAL
attempts; it does not change or deduplicate the original raw K sequence. -/
theorem insertion_rehangAttemptTrace_attempt_count_le_vertices (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1).length ≤ current.vertices.length := by
  apply List.Nodup.length_le_of_subset (insertion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single)
  intro head _
  exact registered head

theorem insertion_rehangAttemptTrace_adjacency_work_le (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1 ≤
      edgeCount current * (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  have seed := rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest
    moved (Or.inr ⟨target, subtree⟩) parents
  have body := insertion_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single
  rw [Nat.mul_add, Nat.mul_two]
  omega

/-- The SAME successful literal stage output inherits md from its actual
attempt trace. No repair payload acceptance or desired output is assumed. -/
theorem insertion_rehangStages_record_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    closureRecordWork (inDegree current) result.records ≤ edgeCount current * jungleDepth current.jungle current.vertices := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
  have executed : repairStages current registered state.headers candidates initial proper = some result := success
  have records := repairAttemptTrace_success_records current registered state.headers candidates initial proper executed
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
  exact insertion_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single

end LNF.Reducible
