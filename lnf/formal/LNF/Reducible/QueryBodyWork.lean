module

public import LNF.Reducible.RepairQueryTrace
import LNF.Reducible.DeletionCaptureWork
import LNF.Reducible.InsertionCaptureAllWork

public section

/-! Query OCCURRENCE accounting for the literal complete rehang caller.
Every visited candidate has a row, including seedless repeats. Exact bridges
to actual attempts transfer d/md and2m primitive charges without treating raw
query headings as Nodup or reusing a static per-header body. Failed rows are
partial accounting; manuscript structural-body interpretation and physical
Python set-pop/container refinement remain separate requirements. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def rehangQueryTrace (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    List (Option V × List V) × Option (Overlay V) :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  repairQueryTrace current registered state.headers candidates overlay proper

theorem rehangQueryTrace_result (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).2 = rehangStages old current oldRegistered oldUnique registered state forest moved region parents :=
  repairQueryTrace_result current registered state.headers _ _ _

theorem rehangQueryTrace_heads (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    realRecordHeads (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 = (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).1 :=
  repairQueryTrace_heads current registered state.headers _ _ _

theorem rehangQueryTrace_member_heads (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) (node : V) :
    memberRecordHeads (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 node = memberRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 node :=
  repairQueryTrace_member_heads current registered state.headers _ _ _ node

theorem rehangQueryTrace_body_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) (weight : V → Nat) :
    closureRecordWork weight (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 = closureRecordWork weight (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 :=
  repairQueryTrace_body_work current registered state.headers _ _ _ weight

theorem rehangQueryTrace_row_count (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1.length = (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).1.length :=
  repairQueryTrace_row_count current registered state.headers _ _ _

/-- Seed scans belong to every actual query row, including repeated
seedless headers; their proven bound remains2m, independently of outcome. -/
theorem rehangQueryTrace_seed_degree_le_twice_edges (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    degreeWork current (realRecordHeads (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1) ≤ 2 * edgeCount current := by
  rw [rehangQueryTrace_heads old current oldRegistered oldUnique registered state forest moved region parents]
  exact rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved region parents

theorem insertion_rehangQueryTrace_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 (node : V) :
    bodyIncidence (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).1 node ≤ parentDepth current.jungle (some node) := by
  change (memberRecordHeads (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).1 node).length ≤ _
  rw [rehangQueryTrace_member_heads old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents node]
  exact insertion_rehangAttemptTrace_body_incidence_le_depth old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single node

theorem insertion_rehangQueryTrace_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    closureRecordWork (inDegree current) (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  rw [rehangQueryTrace_body_work old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents (inDegree current)]
  exact insertion_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single

theorem deletion_rehangQueryTrace_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) (node : V) :
    bodyIncidence (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 node ≤ parentDepth current.jungle (some node) := by
  change (memberRecordHeads (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 node).length ≤ _
  rw [rehangQueryTrace_member_heads old current oldRegistered oldUnique registered state forest moved region parents node]
  exact deletion_rehangAttemptTrace_body_incidence_le_depth old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion node

theorem deletion_rehangQueryTrace_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    closureRecordWork (inDegree current) (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  rw [rehangQueryTrace_body_work old current oldRegistered oldUnique registered state forest moved region parents (inDegree current)]
  exact deletion_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion

/-- Literal queried rows occupy precisely a prefix of the SAME computed
raw K list, including all seedless repeated visits before rejection. -/
theorem rehangQueryTrace_candidate_prefix (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    ∃ remaining, realRecordHeads (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ++ remaining =
      repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved :=
  repairQueryTrace_candidate_prefix current registered state.headers _ _ _

end LNF.Reducible
