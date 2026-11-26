module

public import LNF.Reducible.Provenance

public section

/-! Realize the final effective header map by executing the ordered source
commit log. Lift records read the final dictionary, including later captures.
The proof uses write provenance and lookup coverage, with no oracle output
or forest reconstruction supplied as a premise. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

/-- Value written by one record, including the source's final lift lookup. -/
def commitHeaderValue (overlay : Overlay V) (record : Option V × List V) (v : V) : Option V :=
  match record.1 with
  | none => (overlay.heads v).getD none
  | some h => some h

/-- Last record touching a vertex. The outer Option distinguishes no write
from a recorded write of a root header. -/
def lastHeaderValue (overlay : Overlay V) : List (Option V × List V) → V → Option (Option V)
  | [], _ => none
  | record :: rest, v =>
    match lastHeaderValue overlay rest v with
    | some value => some value
    | none => if v ∈ record.2 then some (commitHeaderValue overlay record v) else none

theorem applyCommitRecord_header_exact (overlay : Overlay V) (record : Option V × List V)
    (state : MaintainedState V) (v : V) :
    (applyCommitRecord overlay record state).headers v =
      if v ∈ record.2 then commitHeaderValue overlay record v else state.headers v := by
  by_cases included : v ∈ record.2
  · rw [if_pos included]
    unfold applyCommitRecord commitHeaderValue
    cases record.1 with
    | none => exact writeHeaders_member state _ _ v included
    | some h => exact writeHeaders_member _ _ _ v included
  · rw [if_neg included]
    exact applyCommitRecord_header_frame overlay record state v included

theorem applyCommitRecords_header_exact (overlay : Overlay V) (records : List (Option V × List V))
    (state : MaintainedState V) (v : V) :
    (applyCommitRecords overlay records state).headers v =
      (lastHeaderValue overlay records v).getD (state.headers v) := by
  induction records generalizing state with
  | nil => rfl
  | cons record rest ih =>
    rw [applyCommitRecords, ih, applyCommitRecord_header_exact]
    cases later : lastHeaderValue overlay rest v with
    | some value => simp only [lastHeaderValue, later, Option.getD_some]
    | none =>
      by_cases included : v ∈ record.2 <;>
        simp only [lastHeaderValue, later, included, if_true, if_false, Option.getD_none, Option.getD_some]

theorem lastHeaderValue_none_iff (overlay : Overlay V) (records : List (Option V × List V)) (v : V) :
    lastHeaderValue overlay records v = none ↔ ∀ record, record ∈ records → v ∉ record.2 := by
  induction records with
  | nil => simp [lastHeaderValue]
  | cons record rest ih =>
    cases later : lastHeaderValue overlay rest v with
    | some value =>
      have touched : ¬ (∀ item, item ∈ rest → v ∉ item.2) := by
        intro excluded
        have absent := ih.mpr excluded
        rw [later] at absent
        contradiction
      simp only [lastHeaderValue, later, Option.some_ne_none, false_iff]
      intro excluded
      exact touched (fun item included => excluded item (List.mem_cons_of_mem record included))
    | none =>
      have excluded := ih.mp later
      by_cases included : v ∈ record.2
      · simp only [lastHeaderValue, later, if_pos included, Option.some_ne_none, false_iff]
        intro allExcluded
        exact allExcluded record List.mem_cons_self included
      · simp only [lastHeaderValue, later, if_neg included, true_iff]
        intro item member
        rcases List.mem_cons.mp member with same | previous
        · subst item; exact included
        · exact excluded item previous

theorem lastBodyHead_none_of_untouched (records : List (Option V × List V)) (v : V)
    (outside : ∀ record, record ∈ records → v ∉ record.2) : lastBodyHead records v = none := by
  cases lastWrite : lastBodyHead records v with
  | none => rfl
  | some h =>
    obtain ⟨body, recorded, included⟩ := lastBodyHead_record records v h lastWrite
    exact False.elim (outside (some h, body) recorded included)

/-- Every last actual write agrees with the final overlay. Earlier real
records may write a different header; their values are not assumed equal. -/
theorem lastHeaderValue_present_exact (overlay : Overlay V) (records : List (Option V × List V))
    (v : V) (value : Option V)
    (prepared : ∀ record, record ∈ records → record.1 = none →
      v ∈ record.2 → ∃ target, overlay.heads v = some target)
    (realWrites : ∀ h, lastBodyHead records v = some h → overlay.heads v = some (some h))
    (written : lastHeaderValue overlay records v = some value) : overlay.heads v = some value := by
  induction records generalizing value with
  | nil => simp [lastHeaderValue] at written
  | cons record rest ih =>
    have preparedRest : ∀ item, item ∈ rest → item.1 = none →
        v ∈ item.2 → ∃ target, overlay.heads v = some target :=
      fun item included => prepared item (List.mem_cons_of_mem record included)
    have realRest : ∀ h, lastBodyHead rest v = some h → overlay.heads v = some (some h) := by
      intro h lastWrite
      apply realWrites h
      cases record with
      | mk head body => simp only [lastBodyHead, lastWrite]
    cases later : lastHeaderValue overlay rest v with
    | some target =>
      have same : target = value := by
        simpa only [lastHeaderValue, later, Option.some.injEq] using written
      subst target
      exact ih value preparedRest realRest later
    | none =>
      have noBody := lastBodyHead_none_of_untouched rest v
        ((lastHeaderValue_none_iff overlay rest v).mp later)
      by_cases included : v ∈ record.2
      · have same : commitHeaderValue overlay record v = value := by
          simpa only [lastHeaderValue, later, if_pos included, Option.some.injEq] using written
        rw [← same]
        cases record with
        | mk head body =>
          cases head with
          | none =>
            obtain ⟨target, present⟩ := prepared (none, body) List.mem_cons_self rfl included
            simp only [commitHeaderValue, present, Option.getD_some]
          | some h =>
            apply realWrites h
            simp only [lastBodyHead, noBody, if_pos included]
      · simp only [lastHeaderValue, later, if_neg included] at written
        contradiction

/-- Initial sparse overrides have a concrete lift-record witness. -/
@[expose] def OverridesRecorded (overlay : Overlay V) : Prop :=
  ∀ v value, overlay.heads v = some value → ∃ record, record ∈ overlay.records ∧ v ∈ record.2

/-- Derive the complete committed header map from the actual log contract.
The initial overrides must be logged and retained, and all lift lookups must
exist. These conditions say nothing about the desired new forest. -/
theorem commitOverlay_effective_headers (initial overlay : Overlay V) (state : MaintainedState V)
    (demotes : List V) (selfEdge : V → Bool) (prepared : PreparedOverlay overlay)
    (exactWrites : LastWriteExact initial overlay) (initialRecorded : OverridesRecorded initial)
    (retained : ∀ record, record ∈ initial.records → record ∈ overlay.records) :
    (commitOverlay overlay demotes selfEdge state).headers = effectiveHeaders state.headers overlay.heads := by
  funext v
  rw [commitOverlay]
  rw [congrFun (applyDemotions_header_frame selfEdge demotes _) v]
  rw [applyCommitRecords_header_exact]
  cases written : lastHeaderValue overlay overlay.records v with
  | some value =>
    have present := lastHeaderValue_present_exact overlay overlay.records v value
      (fun record recorded lift included => prepared record recorded lift v included)
      (fun h lastWrite => by simpa only [lastWrite] using exactWrites v) written
    simp only [Option.getD_some, effectiveHeaders, present]
  | none =>
    have outside := (lastHeaderValue_none_iff overlay overlay.records v).mp written
    have noReal := lastBodyHead_none_of_untouched overlay.records v outside
    have same : overlay.heads v = initial.heads v := by
      simpa only [noReal] using exactWrites v
    have absent : overlay.heads v = none := by
      cases initialValue : initial.heads v with
      | none => exact same.trans initialValue
      | some value =>
        obtain ⟨record, logged, included⟩ := initialRecorded v value initialValue
        exact False.elim (outside record (retained record logged) included)
    simp only [Option.getD_none, effectiveHeaders, absent]

/-- Sparse clear writes are exactly the changed vertices in the scan. -/
theorem clearing_overrides_recorded (old current : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (vertices moved affected : List V) :
    OverridesRecorded (clearingOverlay old current headers strict vertices moved affected) := by
  intro v value present
  let selected := clearingVertices vertices moved affected
  have sparse := clearPass_heads old current headers strict affected selected emptyOverlay v
  change (clearingOverlay old current headers strict vertices moved affected).heads v =
    if v ∈ selected ∧ clearLift old current headers strict affected v ≠ headers v then
      some (clearLift old current headers strict affected v) else none at sparse
  have changed : v ∈ selected ∧ clearLift old current headers strict affected v ≠ headers v := by
    by_cases changed : v ∈ selected ∧ clearLift old current headers strict affected v ≠ headers v
    · exact changed
    · rw [if_neg changed] at sparse
      rw [sparse] at present
      contradiction
  refine ⟨(none, [v]), ?_, List.mem_singleton_self v⟩
  have log := clearPass_records old current headers strict affected selected emptyOverlay
  change (clearingOverlay old current headers strict vertices moved affected).records =
    liftRecords old current headers strict affected selected at log
  rw [log]
  apply List.mem_map.mpr
  refine ⟨v, ?_, rfl⟩
  apply List.mem_filter.mpr
  exact ⟨changed.1, by simpa only [decide_eq_true_eq] using changed.2⟩

/-- Candidate stages append writes and retain every preparation record. -/
theorem repairStages_records_retained (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    ∀ record, record ∈ overlay.records → record ∈ result.records := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact fun _ included => included
  | cons h rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper h) = true
    · cases collected : collectValidate (dynamicCollection I headers overlay proper h (repairSeeds I headers overlay proper h)) with
      | none =>
        rw [repairStages_rejected I registered headers h rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        have continued : repairStages I registered headers rest (writeBody overlay h body)
            (dynamic_collect_preserves_proper I registered headers overlay proper h collected) = some result := by
          rwa [repairStages_collected I registered headers h rest overlay proper seeded body collected] at success
        intro record included
        apply ih _ _ continued record
        exact List.mem_append_left _ included
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper continued

/-- Any successful stage order, starting at source clearing, commits precisely
its effective map. This includes repeated and non-normalized candidates. -/
theorem cleared_repairStages_commit_headers (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved affected candidates : List V)
    (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    let proper := clearing_proper old.jungle current.jungle state.headers strict
      (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
      old.vertices moved affected oldRegistered region parents
    ∀ result, repairStages current registered state.headers candidates initial proper = some result →
      ∀ demotes selfEdge, (commitOverlay result demotes selfEdge state).headers =
        effectiveHeaders state.headers result.heads := by
  dsimp only
  intro result success demotes selfEdge
  have invariants := cleared_repairStages_overlay_invariant old current oldRegistered oldUnique registered
    state forest moved affected candidates region parents result success
  let oldStrict := maintained_strict_headers old oldRegistered oldUnique state forest
  let initial := clearingOverlay old.jungle current.jungle state.headers oldStrict old.vertices moved affected
  let initialProper := clearing_proper old.jungle current.jungle state.headers oldStrict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  have liftOnly := clearing_records_lift_only old.jungle current.jungle state.headers oldStrict
    old.vertices moved affected
  have initialWrites := lastWriteExact_initial initial liftOnly
  have provenance := repairStages_provenance current registered state.headers candidates initial initial initialProper
    initialWrites (validatedRealRecords_lift_only current state.headers initial liftOnly) success
  exact commitOverlay_effective_headers _ result state demotes selfEdge invariants.2.2 provenance.1
    (clearing_overrides_recorded old.jungle current.jungle state.headers _ old.vertices moved affected)
    (repairStages_records_retained current registered state.headers candidates _ _ success)

/-- Bind commit realization to the computed source K order and returned
RepairResult. No HU assumption or desired repaired headers are required. -/
theorem rehangRepair_commit_headers (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) :
    (commitOverlay result.overlay result.demotions selfEdge state).headers =
      effectiveHeaders state.headers result.overlay.heads := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered
    state forest moved region parents success
  rw [same]
  exact cleared_repairStages_commit_headers old current oldRegistered oldUnique registered state forest moved
    _ _ region parents overlay executed _ selfEdge

/-- Actual commit retains proper new ancestry and strict ranks for every
parent link, independently of whether the full forest is reconstructed. -/
theorem rehangRepair_committed_header_geometry (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) :
    let committed := commitOverlay result.overlay result.demotions selfEdge state
    (∀ v p, committed.headers v = some p → current.jungle.Anc p v ∧ p ≠ v) ∧
      StrictHeaders current.jungle committed.headers := by
  dsimp only
  have same := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest
    moved region parents success selfEdge
  have proper := (rehangRepair_overlay_invariant old current oldRegistered oldUnique registered state forest
    moved region parents success).1
  have links : ∀ v p, (commitOverlay result.overlay result.demotions selfEdge state).headers v = some p →
      current.jungle.Anc p v ∧ p ≠ v := by
    intro v p link
    rw [same] at link
    exact proper v p link
  refine ⟨links, ?_⟩
  intro v p link
  have good := links v p link
  exact proper_ancestor_pre_lt good.1 good.2

/-- Queries made after commit use precisely the final overlay chains. -/
theorem rehangRepair_committed_query (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (v head : V) :
    let committed := commitOverlay result.overlay result.demotions selfEdge state
    let committedStrict := (rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered
      state forest moved region parents success selfEdge).2
    let overlayStrict := properEffective_strict current.jungle state.headers result.overlay
      (rehangRepair_overlay_invariant old current oldRegistered oldUnique registered state forest
        moved region parents success).1
    findLoopHead current.jungle committed.headers committedStrict v head =
      findLoopHeadOverlay current.jungle state.headers result.overlay.heads overlayStrict v head := by
  dsimp only
  have same := rehangRepair_commit_headers old current oldRegistered oldUnique registered state forest
    moved region parents success selfEdge
  simp only [findLoopHeadOverlay, same]

/-- Every inherited committed member remains a proper new descendant of
its header. This proves nesting geometry, not current domination or returns. -/
theorem rehangRepair_committed_member_ancestry (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V}
    (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (selfEdge : V → Bool) (head v : V)
    (member : TransitiveMembers (commitOverlay result.overlay result.demotions selfEdge state).headers head v) :
    current.jungle.Anc head v ∧ head ≠ v := by
  have geometry := rehangRepair_committed_header_geometry old current oldRegistered oldUnique registered state forest
    moved region parents success selfEdge
  have ancestor : current.jungle.Anc head v := by
    induction member with
    | direct edge => exact (geometry.1 _ _ edge).1
    | inner _ edge ih => exact ancestor_trans ih (geometry.1 _ _ edge).1
  have earlier := transitive_members_strict current.jungle
    (commitOverlay result.overlay result.demotions selfEdge state).headers
    (fun p v edge => geometry.2 v p edge) member
  refine ⟨ancestor, ?_⟩
  intro same
  rw [same] at earlier
  exact Nat.lt_irrefl _ earlier

end LNF.Reducible
