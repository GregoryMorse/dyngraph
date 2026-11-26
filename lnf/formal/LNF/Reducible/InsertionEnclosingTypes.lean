module

public import LNF.Reducible.InsertionComposedCounts
import LNF.Reducible.RepairTypeOrder

public section

/-!
The ACTUAL enclosing phase preserves every committed type and counter.
Its frozen target header is already reducible in the first repair commit,
derived from computed clearing and stronger incoming-target certification.
Whole-action success derives both executions; affected-header semantic
classification therefore transfers through both phases. Global current
classification and whole forest completeness remain separate obligations.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual computed clearing and completed candidate processing certify
incoming links not only to affected headers, but also to every header whose
old type was not RED. No correctly reconstructed current forest is assumed. -/
theorem rehangRepair_type_targets_certified (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    AffectedTargetsCertified state.headers (repairTypeTargets current.vertices affected state.types) result.overlay := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have certified : AffectedTargetsCertified state.headers (repairTypeTargets current.vertices affected state.types) initial :=
    clearing_type_targets_certified old current oldRegistered oldUnique registered state forest moved region parents
  have prepared := clearing_prepared old.jungle current.jungle state.headers strict old.vertices moved affected
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  rw [same]
  exact (repairStages_overlay_invariant current registered state.headers
    (repairTypeTargets current.vertices affected state.types) candidates initial proper certified prepared executed).2.1

/-- If the frozen target header is already RED and is not demoted in the
before commit, the literal enclosing phase preserves the ENTIRE committed
type function. The actual collected record only repeats that promotion. -/
theorem insertionEnclosingStages_commit_types_frame (I : CollapseInputs V)
    (state : MaintainedState V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle state.headers overlay) (demotes : List V) (selfEdge : V → Bool)
    (source target : V)
    (targetTyped : ∀ head, effectiveHeaders state.headers overlay.heads target = some head →
      head ∉ demotes ∧ (commitOverlay overlay demotes selfEdge state).types head = .reducible)
    {after : Overlay V}
    (completed : insertionEnclosingStages I state.headers overlay proper source target = some after) :
    (commitOverlay after demotes selfEdge state).types =
      (commitOverlay overlay demotes selfEdge state).types := by
  cases read : effectiveHeaders state.headers overlay.heads target with
  | none =>
    have unchanged := insertionEnclosingStages_none I state.headers overlay proper source target read
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    rfl
  | some head =>
    let key := findLoopHeadOverlay I.jungle state.headers overlay.heads
      (properEffective_strict I.jungle state.headers overlay proper) source head
    by_cases guarded : key ≠ head ∧ effectiveHeaders state.headers overlay.heads key ≠ some head
    · cases collected : collectValidate (dynamicCollection I state.headers overlay proper head (fun v => decide (v = key))) with
      | none =>
        have rejected := insertionEnclosingStages_rejected I state.headers overlay proper source target head read guarded collected
        rw [rejected] at completed
        contradiction
      | some body =>
        have executed := insertionEnclosingStages_collected I state.headers overlay proper source target head read guarded collected
        have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
        subst after
        have typed := targetTyped head read
        funext v
        by_cases equal : v = head
        · subst v
          have written : recordedHeader (writeBody overlay head body) head = true :=
            (recordedHeader_iff _ head).mpr ⟨body, List.mem_append_right _ List.mem_cons_self⟩
          calc
            (commitOverlay (writeBody overlay head body) demotes selfEdge state).types head = .reducible := by
              rw [commitOverlay_types_exact, if_neg typed.1, written]
              rfl
            _ = (commitOverlay overlay demotes selfEdge state).types head := typed.2.symm
        · have flags : recordedHeader (writeBody overlay head body) v = recordedHeader overlay v := by
            simp [recordedHeader, writeBody, List.any_append, Ne.symm equal]
          rw [commitOverlay_types_exact, commitOverlay_types_exact, flags]
    · have unchanged : insertionEnclosingStages I state.headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      rfl

/-- Whole ACTUAL composed success derives its first repair run and equality
of EVERY committed type before/after enclosing. Frozen target reducibility
is derived from actual incoming-target certification and computed demotions,
not supplied as a current type oracle or a component success premise. -/
theorem adoptingInsertionForestStages_commit_types_frame (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final)
    (selfEdge : V → Bool) :
    ∃ repaired, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some repaired ∧
      (commitOverlay final.overlay final.demotions selfEdge state).types =
        (commitOverlay repaired.overlay repaired.demotions selfEdge state).types := by
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved region parents source target success
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  have certified := rehangRepair_type_targets_certified old current oldRegistered oldUnique registered state forest moved region parents repairRun
  change AffectedTargetsCertified state.headers (repairTypeTargets current.vertices affected state.types) repaired.overlay at certified
  have demoted := rehangRepair_demoted_header_contract old current oldRegistered oldUnique registered
    state forest moved region parents repairRun
  have targetTyped : ∀ head, effectiveHeaders state.headers repaired.overlay.heads target = some head →
      head ∉ repaired.demotions ∧
        (commitOverlay repaired.overlay repaired.demotions selfEdge state).types head = .reducible := by
    intro head link
    have notDemoted : head ∉ repaired.demotions := by
      intro included
      exact (demoted head included).2.2 target link
    refine ⟨notDemoted, ?_⟩
    rw [commitOverlay_types_exact, if_neg notDemoted]
    by_cases oldRed : state.types head = .reducible
    · rw [oldRed]
      cases recordedHeader repaired.overlay head <;> rfl
    · obtain ⟨body, recorded, _⟩ := certified target head link
        ((repairTypeTargets_mem current.vertices affected state.types registered head).mpr (Or.inr oldRed))
      rw [(recordedHeader_iff repaired.overlay head).mpr ⟨body, recorded⟩]
      rfl
  refine ⟨repaired, repairRun, ?_⟩
  rw [same]
  exact insertionEnclosingStages_commit_types_frame current state repaired.overlay
    (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun)
    repaired.demotions selfEdge source target targetTyped enclosingRun

/-- EVERY computed affected header has the correct live-edge RED/SELF/NONE
classification after BOTH actual phases and their ordered commit. This
semantic classification needs no current HU or completed current oracle;
classification at the remaining headers is a separate obligation. -/
theorem adoptingInsertionForestStages_affected_commit_type (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final)
    (head : V) (affected : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :
    let committed := commitOverlay final.overlay final.demotions (fun h => current.edge h h) state
    (committed.types head = .reducible ↔ ∃ v, current.edge v head = true ∧ staticBack current v head = true) ∧
      (¬ (∃ v, current.edge v head = true ∧ staticBack current v head = true) →
        committed.types head = if current.edge head head then .self else .nonheader) := by
  dsimp only
  obtain ⟨repaired, repairRun, types⟩ := adoptingInsertionForestStages_commit_types_frame old current
    oldRegistered oldUnique registered state forest moved region parents source target success (fun h => current.edge h h)
  rw [types]
  exact rehangRepair_affected_commit_type old current oldRegistered oldUnique registered state forest moved
    region parents repairRun head affected

/-- The enclosing phase preserves ALL actual committed scalar arrays:
EVERY type and BOTH exact counters. Whole success derives the first repair
execution; the unchanged registry and initially exact counters are explicit.
The actual committed header map can still change in the enclosing phase. -/
theorem adoptingInsertionForestStages_commit_scalars_frame (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state) (exactCounts : CountsExact old.vertices state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V)
    {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    ∃ repaired, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some repaired ∧
      (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).types =
        (commitOverlay repaired.overlay repaired.demotions (fun h => current.edge h h) state).types ∧
      (commitOverlay final.overlay final.demotions (fun h => current.edge h h) state).counts =
        (commitOverlay repaired.overlay repaired.demotions (fun h => current.edge h h) state).counts := by
  obtain ⟨repaired, repairRun, types⟩ := adoptingInsertionForestStages_commit_types_frame old current
    oldRegistered oldUnique registered state forest moved region parents source target success (fun h => current.edge h h)
  have finalCounts := adoptingInsertionForestStages_commit_counts_exact old current oldRegistered oldUnique
    registered sameRegistry state forest exactCounts moved region parents source target success (fun h => current.edge h h)
  have repairCounts := rehangRepair_commit_counts_exact old current oldRegistered oldUnique registered sameRegistry
    state forest exactCounts moved region parents repairRun
  exact ⟨repaired, repairRun, types, finalCounts.trans ((congrArg (typeCounts current.vertices) types).trans repairCounts.symm)⟩

end LNF.Reducible
