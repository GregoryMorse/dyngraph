module

public import LNF.Reducible.UniqueBodyWork
import LNF.Reducible.InsertionClearingEntryCases
public import LNF.Reducible.RepairAttemptWork

public section

/-! Actual adopting TREE insertion attempts in the two cases where old
source ancestry or the computed unheaded target derives full entries.
The complementary headed-target/old-nonancestor case is not covered.
No accepting-run, current HU, desired output family or cost is assumed. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

private theorem compatible_clearing_entries (old current : CollapseInputs V)
    (oldValid : ValidInput old)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (compatible : old.jungle.Anc source target ∨
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       effectiveHeaders state.headers initial.heads target = none)) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    NonbackEntries current (effectiveHeaders state.headers initial.heads) := by
  dsimp only at compatible ⊢
  rcases compatible with oldBelow | free
  · exact insertion_clearing_nonback_entries_of_old_source_ancestor old current oldValid oldRegistered oldUnique
      state forest moved source target adopted subtree parents single oldBelow
  · exact nonbackEntries_of_erased_target_none current _ source target free
      (insertion_clearing_nonback_entries_except old current oldValid oldRegistered oldUnique state forest
        moved (Or.inr ⟨target, subtree⟩) parents source target single)

theorem insertion_compatible_rehangAttemptTrace_heads_nodup (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (registered : ∀ node, node ∈ current.vertices)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (compatible : old.jungle.Anc source target ∨
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       effectiveHeaders state.headers initial.heads target = none)) :
    (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1).Nodup := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_lift_only_heads_nodup current valid registered state.headers _ _ _
    (compatible_clearing_entries old current oldValid oldRegistered oldUnique state forest moved source target adopted subtree parents single compatible)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _)

theorem insertion_compatible_rehangAttemptTrace_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (registered : ∀ node, node ∈ current.vertices)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (compatible : old.jungle.Anc source target ∨
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       effectiveHeaders state.headers initial.heads target = none)) (node : V) :
    bodyIncidence (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 node ≤ parentDepth current.jungle (some node) := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_body_incidence_le_depth current valid registered state.headers _ _ _
    (compatible_clearing_entries old current oldValid oldRegistered oldUnique state forest moved source target adopted subtree parents single compatible)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _) node

theorem insertion_compatible_rehangAttemptTrace_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (registered : ∀ node, node ∈ current.vertices)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (compatible : old.jungle.Anc source target ∨
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       effectiveHeaders state.headers initial.heads target = none)) :
    closureRecordWork (inDegree current) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_body_degree_le_depth_edges current valid registered state.headers _ _ _
    (compatible_clearing_entries old current oldValid oldRegistered oldUnique state forest moved source target adopted subtree parents single compatible)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _)

theorem insertion_compatible_rehangAttemptTrace_pop_work_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (registered : ∀ node, node ∈ current.vertices)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (compatible : old.jungle.Anc source target ∨
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       effectiveHeaders state.headers initial.heads target = none)) :
    closureRecordWork (fun _ => 1) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold rehangAttemptTrace
  exact repairAttemptTrace_pop_work_le_depth_edges current valid registered state.headers _ _ _
    (compatible_clearing_entries old current oldValid oldRegistered oldUnique state forest moved source target adopted subtree parents single compatible)
    (clearing_records_lift_only old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved _)

theorem insertion_compatible_rehangAttemptTrace_adjacency_work_le (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (registered : ∀ node, node ∈ current.vertices)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (compatible : old.jungle.Anc source target ∨
      (let strict := maintained_strict_headers old oldRegistered oldUnique state forest
       let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
       let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
       effectiveHeaders state.headers initial.heads target = none)) :
    let trace := rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    degreeWork current trace.1 + closureRecordWork (inDegree current) trace.2.1 ≤
      edgeCount current * (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  have seed := rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
  have body := insertion_compatible_rehangAttemptTrace_body_degree_le_depth_edges old current oldValid valid registered oldRegistered oldUnique state forest moved source target adopted subtree parents single compatible
  rw [Nat.mul_add, Nat.mul_two]
  omega

end LNF.Reducible
