module

public import LNF.Reducible.Repair

@[expose] public section

/-! Exact last-write provenance of effective links in the real repair run.
Lift-only initial records are distinguished from completed collect/validate
records. No classification of a desired oracle forest is assumed. -/

set_option autoImplicit false

namespace LNF.Reducible

open LNF

universe u
variable {V : Type u} [DecidableEq V]

/-- Last real-headed record containing v. Pointer-only lifts do not count. -/
def lastBodyHead (records : List (Option V × List V)) (v : V) : Option V :=
  match records with
  | [] => none
  | (head, body) :: rest =>
    match lastBodyHead rest v with
    | some h => some h
    | none => match head with
      | none => none
      | some h => if v ∈ body then some h else none

theorem lastBodyHead_append_body (records : List (Option V × List V)) (v h : V) (body : List V) :
    lastBodyHead (records ++ [(some h, body)]) v = if v ∈ body then some h else lastBodyHead records v := by
  induction records with
  | nil => by_cases included : v ∈ body <;> simp [lastBodyHead, included]
  | cons record rest ih =>
    cases record with
    | mk head previous =>
      by_cases included : v ∈ body <;> simp [lastBodyHead, ih, included]

theorem lastBodyHead_append_lift (records : List (Option V × List V)) (v : V) (body : List V) :
    lastBodyHead (records ++ [(none, body)]) v = lastBodyHead records v := by
  induction records with
  | nil => rfl
  | cons record rest ih => cases record; simp only [List.cons_append, lastBodyHead, ih]

theorem lastBodyHead_none (records : List (Option V × List V))
    (liftOnly : ∀ record, record ∈ records → record.1 = none) (v : V) : lastBodyHead records v = none := by
  induction records with
  | nil => rfl
  | cons record rest ih =>
    cases record with
    | mk head body =>
      have noHead : head = none := liftOnly (head, body) List.mem_cons_self
      have noRest : ∀ record, record ∈ rest → record.1 = none :=
        fun record included => liftOnly record (List.mem_cons_of_mem _ included)
      simp only [lastBodyHead, ih noRest, noHead]

theorem lastBodyHead_record (records : List (Option V × List V)) (v h : V)
    (written : lastBodyHead records v = some h) : ∃ body, (some h, body) ∈ records ∧ v ∈ body := by
  induction records with
  | nil => simp [lastBodyHead] at written
  | cons record rest ih =>
    cases record with
    | mk head body =>
      cases previous : lastBodyHead rest v with
      | some p =>
        have equal : p = h := by simpa only [lastBodyHead, previous, Option.some.injEq] using written
        subst p
        obtain ⟨before, recorded, member⟩ := ih previous
        exact ⟨before, List.mem_cons_of_mem _ recorded, member⟩
      | none =>
        cases head with
        | none => simp only [lastBodyHead, previous] at written; contradiction
        | some p =>
          by_cases member : v ∈ body
          · have equal : p = h := by simpa only [lastBodyHead, previous, if_pos member, Option.some.injEq] using written
            subst p
            exact ⟨body, List.mem_cons_self, member⟩
          · simp only [lastBodyHead, previous, if_neg member] at written; contradiction

/-- All initial clear records are pointer-only writes. -/
theorem clearing_records_lift_only (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (vertices moved affected : List V) :
    ∀ record, record ∈ (clearingOverlay old new headers strict vertices moved affected).records → record.1 = none := by
  intro record recorded
  have log := clearPass_records old new headers strict affected (clearingVertices vertices moved affected) emptyOverlay
  change (clearingOverlay old new headers strict vertices moved affected).records =
    liftRecords old new headers strict affected (clearingVertices vertices moved affected) at log
  rw [log] at recorded
  obtain ⟨v, _, same⟩ := List.mem_map.mp recorded
  subst record
  rfl

/-- Exact head array as read from the final real-headed write or initial clearing. -/
def LastWriteExact (initial overlay : Overlay V) : Prop :=
  ∀ v, overlay.heads v = match lastBodyHead overlay.records v with
    | none => initial.heads v
    | some h => some (some h)

theorem lastWriteExact_initial (initial : Overlay V)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none) : LastWriteExact initial initial := by
  intro v
  rw [lastBodyHead_none initial.records liftOnly]

theorem writeBody_lastWriteExact (initial overlay : Overlay V) (exactWrites : LastWriteExact initial overlay)
    (h : V) (body : List V) : LastWriteExact initial (writeBody overlay h body) := by
  intro v
  change (if v ∈ body then some (some h) else overlay.heads v) =
    match lastBodyHead (overlay.records ++ [(some h, body)]) v with
    | none => initial.heads v
    | some p => some (some p)
  rw [lastBodyHead_append_body]
  by_cases included : v ∈ body
  · simp only [if_pos included]
  · simp only [if_neg included]
    exact exactWrites v

/-- A real-headed record has a completed validation in an earlier proper overlay. -/
def ValidatedRealRecords (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V) : Prop :=
  ∀ h body, (some h, body) ∈ overlay.records →
    ∃ (before : Overlay V) (proper : ProperEffective I.jungle headers before),
      I.vertices.any (repairSeeds I headers before proper h) = true ∧
      collectValidate (dynamicCollection I headers before proper h (repairSeeds I headers before proper h)) = some body

theorem validatedRealRecords_lift_only (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (liftOnly : ∀ record, record ∈ overlay.records → record.1 = none) : ValidatedRealRecords I headers overlay := by
  intro h body recorded
  have impossible := liftOnly (some h, body) recorded
  contradiction

theorem writeBody_validated_records (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (validated : ValidatedRealRecords I headers overlay) (proper : ProperEffective I.jungle headers overlay)
    (h : V) (body : List V) (seeded : I.vertices.any (repairSeeds I headers overlay proper h) = true)
    (collected : collectValidate (dynamicCollection I headers overlay proper h (repairSeeds I headers overlay proper h)) = some body) :
    ValidatedRealRecords I headers (writeBody overlay h body) := by
  intro p members recorded
  change (some p, members) ∈ overlay.records ++ [(some h, body)] at recorded
  rcases List.mem_append.mp recorded with previous | latest
  · exact validated p members previous
  · have same : (some p, members) = (some h, body) := List.mem_singleton.mp latest
    have headSame : p = h := Option.some.inj (congrArg Prod.fst same)
    have bodySame : members = body := congrArg Prod.snd same
    subst p
    subst members
    exact ⟨overlay, proper, seeded, collected⟩

theorem repairStages_provenance (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (initial overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (exactWrites : LastWriteExact initial overlay)
    (validated : ValidatedRealRecords I headers overlay) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result) :
    LastWriteExact initial result ∧ ValidatedRealRecords I headers result := by
  induction candidates generalizing overlay with
  | nil =>
    have same : overlay = result := Option.some.inj success
    subst result
    exact ⟨exactWrites, validated⟩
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
        exact ih (writeBody overlay h body) _ (writeBody_lastWriteExact initial overlay exactWrites h body)
          (writeBody_validated_records I headers overlay validated proper h body seeded collected) continued
    · have continued : repairStages I registered headers rest overlay proper = some result := by
        simpa only [repairStages, if_neg seeded] using success
      exact ih overlay proper exactWrites validated continued

/-- Complete computed-candidate driver, with no assumed repaired output. -/
theorem rehangStages_provenance (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    ∀ result, rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result →
      LastWriteExact initial result ∧ ValidatedRealRecords current state.headers result := by
  dsimp only
  intro result success
  unfold rehangStages at success
  apply repairStages_provenance current registered state.headers _ _ _ _ _ _ success
  · exact lastWriteExact_initial _ (clearing_records_lift_only old.jungle current.jungle state.headers _ old.vertices moved _)
  · exact validatedRealRecords_lift_only current state.headers _
      (clearing_records_lift_only old.jungle current.jungle state.headers _ old.vertices moved _)

inductive LinkOrigin where
  | committed | lift | collapse
  deriving DecidableEq, Repr

def linkOrigin (initial overlay : Overlay V) (v : V) : LinkOrigin :=
  match lastBodyHead overlay.records v with
  | some _ => .collapse
  | none => match initial.heads v with
    | none => .committed
    | some _ => .lift

theorem linkOrigin_committed (initial overlay : Overlay V) (v : V) :
    linkOrigin initial overlay v = .committed ↔ lastBodyHead overlay.records v = none ∧ initial.heads v = none := by
  cases headValue : lastBodyHead overlay.records v <;> cases initialValue : initial.heads v <;>
    simp [linkOrigin, headValue, initialValue]

theorem linkOrigin_lift (initial overlay : Overlay V) (v : V) :
    linkOrigin initial overlay v = .lift ↔ lastBodyHead overlay.records v = none ∧ ∃ value, initial.heads v = some value := by
  cases headValue : lastBodyHead overlay.records v <;> cases initialValue : initial.heads v <;>
    simp [linkOrigin, headValue, initialValue]

theorem linkOrigin_collapse (initial overlay : Overlay V) (v : V) :
    linkOrigin initial overlay v = .collapse ↔ ∃ h, lastBodyHead overlay.records v = some h := by
  cases headValue : lastBodyHead overlay.records v <;> cases initialValue : initial.heads v <;>
    simp [linkOrigin, headValue, initialValue]

/-- The three provenance classes are disjoint, and each fixes the actual effective value. -/
theorem effective_link_provenance (I : CollapseInputs V) (headers : V → Option V) (initial overlay : Overlay V)
    (exactWrites : LastWriteExact initial overlay) (validated : ValidatedRealRecords I headers overlay) (v : V) :
    (linkOrigin initial overlay v = .committed → effectiveHeaders headers overlay.heads v = headers v) ∧
    (linkOrigin initial overlay v = .lift → ∃ value, initial.heads v = some value ∧
      effectiveHeaders headers overlay.heads v = value) ∧
    (linkOrigin initial overlay v = .collapse → ∃ (h : V) (body : List V) (before : Overlay V) (proper : ProperEffective I.jungle headers before),
      lastBodyHead overlay.records v = some h ∧ (some h, body) ∈ overlay.records ∧ v ∈ body ∧
      effectiveHeaders headers overlay.heads v = some h ∧
      I.vertices.any (repairSeeds I headers before proper h) = true ∧
      collectValidate (dynamicCollection I headers before proper h (repairSeeds I headers before proper h)) = some body) := by
  refine ⟨?_, ?_, ?_⟩
  · intro committed
    obtain ⟨noBody, noLift⟩ := (linkOrigin_committed initial overlay v).mp committed
    have value := exactWrites v
    rw [noBody, noLift] at value
    rw [effectiveHeaders, value]
  · intro lifted
    obtain ⟨noBody, value, liftWrite⟩ := (linkOrigin_lift initial overlay v).mp lifted
    have written := exactWrites v
    rw [noBody, liftWrite] at written
    exact ⟨value, liftWrite, by rw [effectiveHeaders, written]⟩
  · intro collapsed
    obtain ⟨h, lastWrite⟩ := (linkOrigin_collapse initial overlay v).mp collapsed
    obtain ⟨body, recorded, member⟩ := lastBodyHead_record overlay.records v h lastWrite
    obtain ⟨before, proper, seeded, collected⟩ := validated h body recorded
    have value := exactWrites v
    rw [lastWrite] at value
    exact ⟨h, body, before, proper, lastWrite, recorded, member, by rw [effectiveHeaders, value], seeded, collected⟩

/-- An unoverridden committed link retains the old map and its clearing certificate. -/
theorem committed_link_cleared (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (links : ∀ v p, headers v = some p → old.Anc p v) (vertices moved affected : List V)
    (registered : ∀ v, v ∈ vertices) (region : SubtreeRegion old new (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.parent v = new.parent v) (overlay : Overlay V)
    (exactWrites : LastWriteExact (clearingOverlay old new headers strict vertices moved affected) overlay) (v : V)
    (committed : linkOrigin (clearingOverlay old new headers strict vertices moved affected) overlay v = .committed) :
    overlay.heads v = none ∧ effectiveHeaders headers overlay.heads v = headers v ∧
      ∀ p, headers v = some p → p ∉ affected ∧ new.Anc p v ∧ p ≠ v := by
  obtain ⟨noBody, noLift⟩ := (linkOrigin_committed _ overlay v).mp committed
  have value := exactWrites v
  rw [noBody, noLift] at value
  refine ⟨value, by rw [effectiveHeaders, value], ?_⟩
  intro p current
  have cleared : effectiveHeaders headers (clearingOverlay old new headers strict vertices moved affected).heads v = some p := by
    rw [effectiveHeaders, noLift]
    exact current
  exact clearing_effective_good old new headers strict links vertices moved affected registered region parents v p cleared

/-- Lift provenance identifies the exact first surviving element of the old chain. -/
theorem lift_link_cleared (old new : Jungle V) (headers : V → Option V) (strict : StrictHeaders old headers)
    (vertices moved affected : List V) (overlay : Overlay V)
    (exactWrites : LastWriteExact (clearingOverlay old new headers strict vertices moved affected) overlay) (v : V)
    (lifted : linkOrigin (clearingOverlay old new headers strict vertices moved affected) overlay v = .lift) :
    ∃ (target : Option V) (skipped : List V),
      overlay.heads v = some target ∧ effectiveHeaders headers overlay.heads v = target ∧
      ClearRun new headers affected v (headers v) target skipped ∧
      (∀ p, p ∈ skipped → p ∈ affected ∨ ¬ new.Anc p v) ∧
      (target = none ∨ ∃ p, target = some p ∧ p ∉ affected ∧ new.Anc p v ∧ p ≠ v) := by
  obtain ⟨noBody, target, liftWrite⟩ := (linkOrigin_lift _ overlay v).mp lifted
  have written := exactWrites v
  rw [noBody, liftWrite] at written
  have sparse := clearPass_heads old new headers strict affected (clearingVertices vertices moved affected) emptyOverlay v
  change (clearingOverlay old new headers strict vertices moved affected).heads v =
    if v ∈ clearingVertices vertices moved affected ∧ clearLift old new headers strict affected v ≠ headers v then
      some (clearLift old new headers strict affected v) else none at sparse
  rw [liftWrite] at sparse
  have targetEq : target = clearLift old new headers strict affected v := by
    by_cases selected : v ∈ clearingVertices vertices moved affected ∧ clearLift old new headers strict affected v ≠ headers v
    · rw [if_pos selected] at sparse
      exact Option.some.inj sparse
    · rw [if_neg selected] at sparse
      contradiction
  obtain ⟨skipped, run⟩ := clearClimb_run old new headers strict affected v (headers v)
  change ClearRun new headers affected v (headers v) (clearLift old new headers strict affected v) skipped at run
  rw [← targetEq] at run
  refine ⟨target, skipped, written, by rw [effectiveHeaders, written], run, ?_, ?_⟩
  · intro p included
    rcases clearRun_skipped run p included with stale | invalid
    · exact Or.inl stale
    · exact Or.inr (fun ancestor => invalid ((ancestor_iff_interval new p v).mp ancestor))
  · cases value : target with
    | none => exact Or.inl rfl
    | some p =>
      have computed : clearLift old new headers strict affected v = some p := targetEq.symm.trans value
      have good := clearLift_good old new headers strict affected v p computed
      exact Or.inr ⟨p, rfl, good⟩

/-- Bind all record witnesses and last-write data to the actual returned repair overlay. -/
theorem rehangRepair_provenance (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    ∀ result, rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result →
      LastWriteExact initial result.overlay ∧ ValidatedRealRecords current state.headers result.overlay := by
  dsimp only
  intro result success
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [same]
  exact rehangStages_provenance old current oldRegistered oldUnique registered state forest moved region parents overlay executed

end LNF.Reducible