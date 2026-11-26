module

public import LNF.Reducible.RepairStructuralTrace
public import LNF.Reducible.QueryBodyWork
import LNF.Reducible.DeletionCaptureWork
import LNF.Reducible.InsertionCaptureAllWork

public section

/-! Chronological structural envelopes for the SAME literal rehang caller.
Every queried occurrence is retained. Per-node envelope headings are a
Sublist of actual attempt headings; internally derived attempt uniqueness
therefore bounds structural d/md incidence, including final rejection.
Physical Python runtime and optional enclosing stages remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem repairStructuralTrace_incidence_of_attempt_unique (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (unique : (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1).Nodup)
    (node : V) :
    bodyIncidence (repairStructuralTrace I registered headers candidates overlay proper).1 node ≤
      parentDepth I.jungle (some node) := by
  change (memberRecordHeads (repairStructuralTrace I registered headers candidates overlay proper).1 node).length ≤
    (parentChain I.jungle (some node)).length
  apply List.Nodup.length_le_of_subset
    (unique.sublist (repairStructuralTrace_member_heads_sublist I registered headers candidates overlay proper node))
  intro head included
  obtain ⟨body, recorded, member⟩ := memberRecordHeads_sound _ node head included
  exact parentChain_complete I.jungle head node
    ((repairStructuralTrace_body_facts I registered headers candidates overlay proper head body recorded).2 node member).1

theorem repairStructuralTrace_weight_of_attempt_unique (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (weight : V → Nat)
    (unique : (realRecordHeads (repairAttemptTrace I registered headers candidates overlay proper).2.1).Nodup) :
    closureRecordWork weight (repairStructuralTrace I registered headers candidates overlay proper).1 ≤
      vertexWeightSum weight I.vertices * jungleDepth I.jungle I.vertices := by
  let rows := (repairStructuralTrace I registered headers candidates overlay proper).1
  have facts := repairStructuralTrace_body_facts I registered headers candidates overlay proper
  calc
    closureRecordWork weight rows ≤ vertexWeightSum (fun node => weight node * bodyIncidence rows node) I.vertices :=
      closureRecordWork_le_registry_incidence weight rows I.vertices registered
        (fun head body recorded => (facts head body recorded).1)
    _ ≤ vertexWeightSum (fun node => weight node * jungleDepth I.jungle I.vertices) I.vertices := by
      apply vertexWeightSum_mono
      intro node included
      exact Nat.mul_le_mul_left _ (Nat.le_trans
        (repairStructuralTrace_incidence_of_attempt_unique I registered headers candidates overlay proper unique node)
        (parentDepth_le_jungleDepth I.jungle I.vertices included))
    _ = vertexWeightSum weight I.vertices * jungleDepth I.jungle I.vertices :=
      vertexWeightSum_mul_right weight _ I.vertices

theorem repairStructuralTrace_pop_work_le_structural_degree (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    closureRecordWork (fun _ => 1) (repairAttemptTrace I registered headers candidates overlay proper).2.1 ≤
      closureRecordWork (inDegree I) (repairStructuralTrace I registered headers candidates overlay proper).1 := by
  have actual := repairStructuralTrace_attempt_work I registered headers candidates overlay proper (fun _ => 1)
  have envelope : closureRecordWork (fun _ => 1) (repairStructuralTrace I registered headers candidates overlay proper).1 ≤
      closureRecordWork (inDegree I) (repairStructuralTrace I registered headers candidates overlay proper).1 := by
    apply vertexWeightSum_mono
    rintro ⟨head, body⟩ recorded
    cases head with
    | none => exact Nat.le_refl _
    | some head =>
      apply vertexWeightSum_mono
      intro node included
      obtain ⟨ancestor, different⟩ :=
        (repairStructuralTrace_body_facts I registered headers candidates overlay proper head body recorded).2 node included
      exact proper_descendant_inDegree_positive I valid registered head node ancestor different
  exact Nat.le_trans actual envelope

@[expose] def rehangStructuralTrace (old current : CollapseInputs V)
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
  repairStructuralTrace current registered state.headers candidates overlay proper

theorem rehangStructuralTrace_result (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).2 = rehangStages old current oldRegistered oldUnique registered state forest moved region parents :=
  repairStructuralTrace_result current registered state.headers _ _ _

theorem rehangStructuralTrace_heads (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    realRecordHeads (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 = (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).1 :=
  repairStructuralTrace_heads current registered state.headers _ _ _

theorem rehangStructuralTrace_member_heads_sublist (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) (node : V) :
    (memberRecordHeads (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 node).Sublist
      (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1) :=
  repairStructuralTrace_member_heads_sublist current registered state.headers _ _ _ node

theorem rehangStructuralTrace_body_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) (weight : V → Nat) :
    closureRecordWork weight (rehangQueryTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ≤
      closureRecordWork weight (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 :=
  repairStructuralTrace_body_work current registered state.headers _ _ _ weight

theorem rehangStructuralTrace_row_count (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1.length = (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).1.length :=
  repairStructuralTrace_row_count current registered state.headers _ _ _

/-- Seed scans belong to every actual query row, including repeated
seedless headers; their proven bound remains2m, independently of outcome. -/
theorem rehangStructuralTrace_seed_degree_le_twice_edges (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    degreeWork current (realRecordHeads (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1) ≤ 2 * edgeCount current := by
  rw [rehangStructuralTrace_heads old current oldRegistered oldUnique registered state forest moved region parents]
  exact rehangAttemptTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved region parents

theorem insertion_rehangStructuralTrace_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 (node : V) :
    bodyIncidence (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).1 node ≤ parentDepth current.jungle (some node) := by
  exact repairStructuralTrace_incidence_of_attempt_unique current registered state.headers _ _ _
    (insertion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single) node

theorem insertion_rehangStructuralTrace_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    closureRecordWork (inDegree current) (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  exact repairStructuralTrace_weight_of_attempt_unique current registered state.headers _ _ _ (inDegree current)
    (insertion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single)

theorem deletion_rehangStructuralTrace_body_incidence_le_depth (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) (node : V) :
    bodyIncidence (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 node ≤ parentDepth current.jungle (some node) := by
  exact repairStructuralTrace_incidence_of_attempt_unique current registered state.headers _ _ _
    (deletion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion) node

theorem deletion_rehangStructuralTrace_body_degree_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    closureRecordWork (inDegree current) (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  exact repairStructuralTrace_weight_of_attempt_unique current registered state.headers _ _ _ (inDegree current)
    (deletion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion)

/-- Literal queried rows occupy precisely a prefix of the SAME computed
raw K list, including all seedless repeated visits before rejection. -/
theorem rehangStructuralTrace_candidate_prefix (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node) :
    ∃ remaining, realRecordHeads (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ++ remaining =
      repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved :=
  repairStructuralTrace_candidate_prefix current registered state.headers _ _ _

theorem insertion_rehangStructuralTrace_pop_work_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    closureRecordWork (fun _ => 1) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  exact Nat.le_trans (repairStructuralTrace_pop_work_le_structural_degree current valid registered state.headers _ _ _)
    (insertion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single)

theorem insertion_rehangStructuralTrace_adjacency_work_le (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    let trace := rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
    degreeWork current (realRecordHeads trace.1) + closureRecordWork (inDegree current) trace.1 ≤
      edgeCount current * (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  have seed := rehangStructuralTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents
  have body := insertion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single
  rw [Nat.mul_add, Nat.mul_two]
  omega

theorem deletion_rehangStructuralTrace_pop_work_le_depth_edges (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    closureRecordWork (fun _ => 1) (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved region parents).2.1 ≤
      edgeCount current * jungleDepth current.jungle current.vertices := by
  exact Nat.le_trans (repairStructuralTrace_pop_work_le_structural_degree current valid registered state.headers _ _ _)
    (deletion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion)

theorem deletion_rehangStructuralTrace_adjacency_work_le (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true) :
    let trace := rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents
    degreeWork current (realRecordHeads trace.1) + closureRecordWork (inDegree current) trace.1 ≤
      edgeCount current * (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  have seed := rehangStructuralTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique registered state forest moved region parents
  have body := deletion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique registered state forest moved region parents inclusion
  rw [Nat.mul_add, Nat.mul_two]
  omega

end LNF.Reducible
