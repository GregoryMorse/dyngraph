module

import LNF.Reducible.InsertionRecomputeRun
import LNF.Reducible.ClassifiedCaptureOnce
public import LNF.Reducible.InsertionCaptureOnce

public section

/-! Globally distinct ACTUAL TREE insertion attempt headings, whether the
whole repair accepts or rejects. Recompute NONE uses exact failed-phase
composition. Recompute SOME derives all classified-walk BEFORE invariants
from that phase ALONE. A last failed walk body remains an accounting record.
No current HU, whole repair acceptance or wanted result certificate is used. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- The computed-headed target case includes both OLD source ancestry
possibilities and EVERY accepting/rejecting source-walk outcome. -/
theorem insertion_headed_rehangAttemptTrace_heads_nodup (old current : CollapseInputs V)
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
 :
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
  cases recomputed : repairStages current registered state.headers recompute initial proper with
  | none =>
    exact rehang_recompute_rejected_attempt_heads_nodup old current oldRegistered oldUnique registered state forest
      moved target subtree parents recomputed
  | some prepared =>
    have invariants := insertion_recompute_run_invariants old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single prepared recomputed
    obtain ⟨preparedProper, entries, retained, backs, returned, _, movedExact⟩ := invariants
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

/-- ALL adopting TREE rehangs derive global attempt-heading uniqueness
from primitive old R1, validity, D2/TREE/single-insertion inputs. Computed
target-header and recomputation outcomes are decided INTERNALLY. Arbitrary
original raw candidate repeats and a final failed attempt are retained. -/
theorem insertion_rehangAttemptTrace_heads_nodup (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ v, v ∈ moved ↔ current.jungle.Anc target v)
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
 :
    (realRecordHeads (rehangAttemptTrace old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents).2.1).Nodup := by
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  cases link : effectiveHeaders state.headers initial.heads target with
  | none =>
    exact insertion_compatible_rehangAttemptTrace_heads_nodup old current oldValid valid registered oldRegistered oldUnique
      state forest moved source target adopted subtree parents single (Or.inr link)
  | some outer =>
    exact insertion_headed_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved source target adopted subtree parents single ⟨outer, link⟩

end LNF.Reducible
