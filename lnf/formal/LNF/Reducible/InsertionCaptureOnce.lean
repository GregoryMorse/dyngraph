module

import LNF.Reducible.ClassifiedCaptureOnce
public import LNF.Reducible.InsertionCompatibleCaptureWork

public section

/-! Global uniqueness for the literal accepting TREE insertion rehang,
including the previously uncovered computed-headed target case. Every
recomputation/source-walk invariant is derived from primitive inputs and
ACTUAL acceptance, not supplied as a wanted current family certificate.
Rejection before these derived invariants remains a separate obligation. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem insertion_headed_rehangRepair_attempt_heads_nodup (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (headed :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      ∃ outer, effectiveHeaders state.headers initial.heads target = some outer)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents = some result) :
    (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1).Nodup := by
  dsimp only at headed
  let region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved) := Or.inr ⟨target, subtree⟩
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let recompute := recomputeCandidates current.jungle old.vertices moved affected
  let walks := reattachmentCandidates current.jungle old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have certificate := insertion_rehangRepair_recompute_entries_origins_without_hu old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success
  dsimp only at certificate
  obtain ⟨prepared, preparedProper, recomputed, _, entries, retained, backs, returned, _, movedExact⟩ := certificate
  have liftOnly : ∀ record, record ∈ initial.records → record.1 = none :=
    clearing_records_lift_only old.jungle current.jungle state.headers strict old.vertices moved affected
  have phaseUnique : recompute.Nodup := recomputeCandidates_nodup current.jungle old.vertices moved affected oldUnique
  have preparedUnique := repairStages_lift_only_heads_nodup_of_candidates_nodup current registered state.headers
    recompute phaseUnique initial proper liftOnly recomputed
  have preparedHeads := repairStages_lift_only_real_heads_sublist current registered state.headers
    recompute initial proper liftOnly recomputed
  have covered : RecordedBackMembers current state.headers prepared := by
    intro head recorded raw edge back
    exact backs head raw (preparedHeads.subset recorded) edge back
  have sourceAncestors : ∀ head, head ∈ walks → current.jungle.Anc head source := by
    intro head included
    exact (insertion_reattachment_candidates_iff_ancestor current.jungle old.vertices moved oldRegistered oldUnique
      source target adopted subtree head).mp included
  have joint := insertion_classified_attempt_record_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single headed prepared
    (fun head included raw edge back => backs head raw included edge back) walks sourceAncestors prepared preparedProper
    returned entries (fun head included node natural => (movedExact head included node).mpr natural)
    (fun _ _ member => member) retained covered preparedUnique
  change (realRecordHeads (repairAttemptTrace current registered state.headers (recompute ++ walks) initial proper).2.1).Nodup
  rw [repairAttemptTrace_append_records current registered state.headers recompute walks initial proper preparedProper recomputed,
    realRecordHeads_append]
  rw [← repairStages_lift_only_real_heads current registered state.headers recompute initial proper liftOnly recomputed]
  exact joint

/-- ALL accepting adopting TREE first repairs derive globally distinct
attempt headings. Computed target-header cases are decided internally;
no OLD-ancestry or target-root/header restriction is a caller premise. -/
theorem insertion_rehangRepair_attempt_heads_nodup (old current : CollapseInputs V)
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
    (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1).Nodup := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  cases link : effectiveHeaders state.headers initial.heads target with
  | none =>
    exact insertion_compatible_rehangAttemptTrace_heads_nodup old current oldValid valid registered oldRegistered oldUnique
      state forest moved source target adopted subtree parents single (Or.inr link)
  | some outer =>
    exact insertion_headed_rehangRepair_attempt_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single ⟨outer, link⟩ success

/-- The literal successful output records, rather than a per-header map,
inherit exactly the same distinct capture headings as its actual trace. -/
theorem insertion_rehangRepair_record_heads_nodup (old current : CollapseInputs V)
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
    (realRecordHeads result.overlay.records).Nodup := by
  have unique := insertion_rehangRepair_attempt_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single success
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents success
  rw [same]
  have liftOnly := clearing_records_lift_only old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) old.vertices moved
    (affectedSet old.jungle current.jungle state.headers (maintained_strict_headers old oldRegistered oldUnique state forest)
      state.types old.vertices moved)
  have bridge := repairStages_lift_only_real_heads current registered state.headers _ _ _ liftOnly executed
  rw [bridge]
  exact unique

/-- The actual early-rejection branch is globally distinct without an
accepting whole repair or a desired computed family boundary. The actual
second phase is not entered after failed recomputation. -/
theorem rehang_recompute_rejected_attempt_heads_nodup (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (target : V)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (recomputeRejected :
      let strict := maintained_strict_headers old oldRegistered oldUnique state forest
      let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
      let recompute := recomputeCandidates current.jungle old.vertices moved affected
      let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
      let proper := clearing_proper old.jungle current.jungle state.headers strict
        (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
        old.vertices moved affected oldRegistered (Or.inr ⟨target, subtree⟩) parents
      repairStages current registered state.headers recompute initial proper = none) :
    (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents).2.1).Nodup := by
  dsimp only at recomputeRejected
  unfold rehangAttemptTrace repairCandidates
  exact repairAttemptTrace_rejected_first_heads_nodup current registered state.headers _ _
    (recomputeCandidates_nodup current.jungle old.vertices moved _ oldUnique) _ _ recomputeRejected

end LNF.Reducible
