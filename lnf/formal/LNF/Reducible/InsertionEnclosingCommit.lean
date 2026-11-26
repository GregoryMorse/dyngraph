module

public import LNF.Reducible.InsertionAdoptingPairEntries
public import LNF.Reducible.CommitHeaders

public section

/-!
Actual two-phase insertion commit realization. The real enclosing execution
preserves prepared lift reads, exact last writes and every prefix record.
Whole action success derives the complete log contract from computed clearing.
The actual ordered commit then realizes EVERY final effective header value.
No current oracle, HU or desired maintained forest is an input.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

/-- Actual accepting enclosing execution preserves the concrete commit
contract: defined lift lookups, exact last-headed writes, and ALL old records.
The positive branch appends the real capture; other branches preserve the
whole overlay. No current forest classification or desired map is supplied. -/
theorem insertionEnclosingStages_commit_contract (I : CollapseInputs V)
    (headers : V → Option V) (initial overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (source target : V)
    (prepared : PreparedOverlay overlay) (exactWrites : LastWriteExact initial overlay) {after : Overlay V}
    (completed : insertionEnclosingStages I headers overlay proper source target = some after) :
    PreparedOverlay after ∧ LastWriteExact initial after ∧
      (∀ record, record ∈ overlay.records → record ∈ after.records) := by
  cases read : effectiveHeaders headers overlay.heads target with
  | none =>
    have unchanged := insertionEnclosingStages_none I headers overlay proper source target read
    have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
    subst after
    exact ⟨prepared, exactWrites, fun _ included => included⟩
  | some head =>
    let key := findLoopHeadOverlay I.jungle headers overlay.heads (properEffective_strict I.jungle headers overlay proper) source head
    by_cases guarded : key ≠ head ∧ effectiveHeaders headers overlay.heads key ≠ some head
    · cases collected : collectValidate (dynamicCollection I headers overlay proper head (fun v => decide (v = key))) with
      | none =>
        have rejected := insertionEnclosingStages_rejected I headers overlay proper source target head read guarded collected
        rw [rejected] at completed
        contradiction
      | some body =>
        have executed := insertionEnclosingStages_collected I headers overlay proper source target head read guarded collected
        have same : writeBody overlay head body = after := Option.some.inj (executed.symm.trans completed)
        subst after
        refine ⟨writeBody_prepared overlay prepared head body,
          writeBody_lastWriteExact initial overlay exactWrites head body, ?_⟩
        intro record included
        exact List.mem_append_left _ included
    · have unchanged : insertionEnclosingStages I headers overlay proper source target = some overlay := by
        rw [insertionEnclosingStages, read]
        dsimp only
        exact if_neg guarded
      have same : overlay = after := Option.some.inj (unchanged.symm.trans completed)
      subst after
      exact ⟨prepared, exactWrites, fun _ included => included⟩

/-- Whole ACTUAL composed success derives the complete source commit-log
contract from its computed clearing and both literal phase executions.
Initial overrides are recorded; lift reads exist; every final header agrees
with its last body write; EVERY clearing record survives. No correctly
reconstructed overlay or separately supplied component run is a premise. -/
theorem adoptingInsertionForestStages_commit_contract (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    PreparedOverlay final.overlay ∧ LastWriteExact initial final.overlay ∧ OverridesRecorded initial ∧
      (∀ record, record ∈ initial.records → record ∈ final.overlay.records) := by
  dsimp only
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  obtain ⟨repaired, repairRun, after, enclosingRun, same⟩ := adoptingInsertionForestStages_result old current
    oldRegistered oldUnique registered state forest moved region parents source target success
  have repairedPrepared := (rehangRepair_overlay_invariant old current oldRegistered oldUnique registered state forest
    moved region parents repairRun).2.2
  have repairedWrites := (rehangRepair_provenance old current oldRegistered oldUnique registered state forest moved region parents
    repaired repairRun).1
  have afterContract := insertionEnclosingStages_commit_contract current state.headers initial repaired.overlay
    (rehangRepair_returned_proper old current oldRegistered oldUnique registered state forest moved region parents repairRun)
    source target repairedPrepared repairedWrites enclosingRun
  have recorded := clearing_overrides_recorded old.jungle current.jungle state.headers strict old.vertices moved affected
  obtain ⟨overlay, executed, overlaySame, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest
    moved region parents repairRun
  have retained : ∀ record, record ∈ initial.records → record ∈ repaired.overlay.records := by
    rw [overlaySame]
    unfold rehangStages at executed
    dsimp only at executed
    exact repairStages_records_retained current registered state.headers _ _ _ executed
  rw [same]
  exact ⟨afterContract.1, afterContract.2.1, recorded,
    fun record included => afterContract.2.2 record (retained record included)⟩

/-- The ACTUAL ordered commit of BOTH accepting insertion forest phases
realizes EVERY final effective header value, including explicit root writes
and later-overwritten lift reads. Its entire log contract is derived from
whole success; no current HU/oracle or wanted committed map is assumed. -/
theorem adoptingInsertionForestStages_commit_headers (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) (source target : V) {final : RepairResult V}
    (success : adoptingInsertionForestStages old current oldRegistered oldUnique registered state forest moved region parents source target = some final)
    (selfEdge : V → Bool) :
    (commitOverlay final.overlay final.demotions selfEdge state).headers =
      effectiveHeaders state.headers final.overlay.heads := by
  have contract := adoptingInsertionForestStages_commit_contract old current oldRegistered oldUnique registered state forest moved
    region parents source target success
  dsimp only at contract
  exact commitOverlay_effective_headers _ final.overlay state final.demotions selfEdge
    contract.1 contract.2.1 contract.2.2.1 contract.2.2.2

end LNF.Reducible
