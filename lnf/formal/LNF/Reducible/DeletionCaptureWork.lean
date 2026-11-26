module

public import LNF.Reducible.UniqueBodyWork
public import LNF.Reducible.RepairAttemptWork

public section

/-! Full edge-loss rehang callers derive initial entries from primitive
old R1, valid old/current inputs, D2 and edge inclusion. The literal source
clearing and candidate sequence yield global d/md body charges, including
rejection. Repeated seedless queries still cost seed scans separately. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem deletion_rehangAttemptTrace_heads_nodup (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1).Nodup := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_lift_only_heads_nodup current valid registered state.headers _ _ _
    (deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique state forest moved region parents inclusion)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _)

theorem deletion_rehangAttemptTrace_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) (node : V) :
    bodyIncidence (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 node ≤ parentDepth current.jungle (some node) := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_body_incidence_le_depth current valid registered state.headers _ _ _
    (deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique state forest moved region parents inclusion)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _) node

theorem deletion_rehangAttemptTrace_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    closureRecordWork (inDegree current) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_body_degree_le_depth_edges current valid registered state.headers _ _ _
    (deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique state forest moved region parents inclusion)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _)

theorem deletion_rehangAttemptTrace_pop_work_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    closureRecordWork (fun _ => 1) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_pop_work_le_depth_edges current valid registered state.headers _ _ _
    (deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique state forest moved region parents inclusion)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _)

/-- Actual seed queries retain their two-phase multiplicity; only the
attempt bodies improve from 2md to md. No accepting-run premise is used. -/
theorem deletion_rehangAttemptTrace_adjacency_work_le (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents
    degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1 ≤
      edgeCount current * (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  have seed := rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved region parents
  have body := deletion_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion
  rw [Nat.mul_add, Nat.mul_two]
  omega

/-- The SAME successful literal rehangStages result has the md record
charge; success does not supply a desired output forest or family. -/
theorem deletion_rehangStages_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    {result : Overlay V}
    (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    closureRecordWork (inDegree current) result.records ≤ edgeCount current * jungleDepth current.jungle current.vertices := by
  exact repairStages_lift_only_body_degree_le_depth_edges current valid registered state.headers _ _ _
    (deletion_clearing_nonback_entries old current oldValid oldRegistered oldUnique state forest moved region parents inclusion)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _) success

end LNF.Reducible
