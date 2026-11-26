module

public import LNF.Reducible.RepairAcceptance

public section

/-! Actual affected-header record coverage and exact demotion semantics.
Clearing certificates, candidate coverage and live back seeds force each
successful repair to record every affected live header. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF ReducibleFlow.Formal
universe u
variable {V : Type u} [DecidableEq V]

theorem recordedHeader_writeBody_preserved (overlay : Overlay V) (head : V) (body : List V)
    (other : V) (recorded : recordedHeader overlay other = true) :
    recordedHeader (writeBody overlay head body) other = true := by
  obtain ⟨members, included⟩ := (recordedHeader_iff overlay other).mp recorded
  exact (recordedHeader_iff (writeBody overlay head body) other).mpr ⟨members, List.mem_append_left _ included⟩

theorem recordedHeader_writeBody_self (overlay : Overlay V) (head : V) (body : List V) :
    recordedHeader (writeBody overlay head body) head = true := by
  exact (recordedHeader_iff (writeBody overlay head body) head).mpr
    ⟨body, List.mem_append_right _ (List.mem_singleton_self _)⟩

theorem repairStages_record_preserved (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) {result : Overlay V}
    (success : repairStages I registered headers candidates overlay proper = some result)
    (head : V) (recorded : recordedHeader overlay head = true) : recordedHeader result head = true := by
  induction candidates generalizing overlay with
  | nil =>
    have equal := Option.some.inj success
    subst result
    exact recorded
  | cons other rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper other) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper other) with
      | none =>
        rw [repairStages_rejected I registered headers other rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        rw [repairStages_collected I registered headers other rest overlay proper seeded body collected] at success
        exact ih _ _ success (recordedHeader_writeBody_preserved overlay other body head recorded)
    · rw [repairStages_seedless I registered headers other rest overlay proper (Bool.eq_false_iff.mpr seeded)] at success
      exact ih overlay proper success recorded

theorem affected_back_seed_or_record (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (affected : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (certified : AffectedTargetsCertified headers affected overlay)
    (head : V) (affectedHead : head ∈ affected) (source : V) (edge : I.edge source head = true)
    (back : staticBack I source head = true) :
    recordedHeader overlay head = true ∨ I.vertices.any (repairSeeds I headers overlay proper head) = true := by
  by_cases present : recordedHeader overlay head = true
  · exact Or.inl present
  · let query := findLoopHeadOverlay I.jungle headers overlay.heads
      (properEffective_strict I.jungle headers overlay proper) source head
    have different : query ≠ head := findLoopHead_ne_query_header I.jungle
      (effectiveHeaders headers overlay.heads) (properEffective_strict I.jungle headers overlay proper)
      source head ((staticBack_iff I source head).mp back).1
    have unabsorbed : effectiveHeaders headers overlay.heads query ≠ some head := by
      intro link
      obtain ⟨body, recorded, _⟩ := certified query head link affectedHead
      exact present ((recordedHeader_iff overlay head).mpr ⟨body, recorded⟩)
    have selected : repairSeeds I headers overlay proper head query = true :=
      (repairSeeds_iff I headers overlay proper head query).mpr
        ⟨source, registered source, edge, back, rfl, different, unabsorbed⟩
    exact Or.inr (List.any_eq_true.mpr ⟨query, registered query, selected⟩)

theorem repairStages_affected_back_recorded (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (affected candidates : List V) (overlay : Overlay V)
    (proper : ProperEffective I.jungle headers overlay) (certified : AffectedTargetsCertified headers affected overlay)
    (head : V) (affectedHead : head ∈ affected) (candidate : head ∈ candidates)
    (source : V) (edge : I.edge source head = true) (back : staticBack I source head = true)
    {result : Overlay V} (success : repairStages I registered headers candidates overlay proper = some result) :
    recordedHeader result head = true := by
  induction candidates generalizing overlay with
  | nil => exact False.elim (List.not_mem_nil candidate)
  | cons other rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper other) = true
    · cases collected : collectValidate (repairCollection I headers overlay proper other) with
      | none =>
        rw [repairStages_rejected I registered headers other rest overlay proper seeded collected] at success
        contradiction
      | some body =>
        rw [repairStages_collected I registered headers other rest overlay proper seeded body collected] at success
        by_cases same : head = other
        · subst other
          exact repairStages_record_preserved I registered headers rest _ _ success head
            (recordedHeader_writeBody_self overlay head body)
        · have later : head ∈ rest := (List.mem_cons.mp candidate).resolve_left same
          exact ih _ _ (writeBody_targets_certified headers affected overlay certified other body) later success
    · rw [repairStages_seedless I registered headers other rest overlay proper (Bool.eq_false_iff.mpr seeded)] at success
      by_cases same : head = other
      · subst other
        rcases affected_back_seed_or_record I registered headers affected overlay proper certified head affectedHead source edge back
          with recorded | forced
        · exact repairStages_record_preserved I registered headers rest overlay proper success head recorded
        · exact False.elim (seeded forced)
      · have later : head ∈ rest := (List.mem_cons.mp candidate).resolve_left same
        exact ih overlay proper certified later success

theorem validated_record_has_back (I : CollapseInputs V) (headers : V → Option V) (overlay : Overlay V)
    (validated : ValidatedRealRecords I headers overlay) (head : V) (recorded : recordedHeader overlay head = true) :
    ∃ source, I.edge source head = true ∧ staticBack I source head = true := by
  obtain ⟨body, included⟩ := (recordedHeader_iff overlay head).mp recorded
  obtain ⟨before, proper, seeded, _⟩ := validated head body included
  obtain ⟨key, _, selected⟩ := List.any_eq_true.mp seeded
  obtain ⟨source, _, edge, back, _, _, _⟩ := (repairSeeds_iff I headers before proper head key).mp selected
  exact ⟨source, edge, back⟩


/-- In the actual computed candidate run an affected header is recorded exactly when a live back edge survives. -/
theorem rehangStages_affected_recorded_iff_back (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : Overlay V} (success : rehangStages old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V) (affectedHead : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :
    recordedHeader result head = true ↔ ∃ source, current.edge source head = true ∧ staticBack current source head = true := by
  constructor
  · exact validated_record_has_back current state.headers result
      (rehangStages_provenance old current oldRegistered oldUnique registered state forest moved region parents result success).2 head
  · rintro ⟨source, edge, back⟩
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
    let initial := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
    have ancestry := (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    have proper := clearing_proper old.jungle current.jungle state.headers strict ancestry
      old.vertices moved affected oldRegistered region parents
    have certified := clearing_targets_certified old.jungle current.jungle state.headers strict ancestry
      old.vertices moved affected oldRegistered region parents
    have candidate : head ∈ candidates :=
      (repairCandidates_mem old.jungle current.jungle state.headers strict state.types old.vertices moved oldRegistered head).mpr
        (Or.inr (Or.inl affectedHead))
    exact repairStages_affected_back_recorded current registered state.headers affected candidates initial proper certified
      head affectedHead candidate source edge back success

/-- The returned repair overlay has the same exact live-header criterion. -/
theorem rehangRepair_affected_recorded_iff_back (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V) (affectedHead : head ∈ affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) :
    recordedHeader result.overlay head = true ↔ ∃ source, current.edge source head = true ∧ staticBack current source head = true := by
  obtain ⟨overlay, executed, same, _⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [same]
  exact rehangStages_affected_recorded_iff_back old current oldRegistered oldUnique registered state forest moved region parents executed head affectedHead

/-- Demotion means an old reducible affected header has lost all live back edges; no desired oracle output is a premise. -/
theorem rehangRepair_demotions_back_exact (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result)
    (head : V) :
    head ∈ result.demotions ↔
      head ∈ affectedSet old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved ∧
      state.types head = .reducible ∧ ¬ ∃ source, current.edge source head = true ∧ staticBack current source head = true := by
  obtain ⟨overlay, _, same, demotions⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  rw [demotions, demotedHeaders_mem]
  constructor
  · rintro ⟨affectedHead, reducible, absent⟩
    refine ⟨affectedHead, reducible, ?_⟩
    intro back
    have recorded := (rehangRepair_affected_recorded_iff_back old current oldRegistered oldUnique registered
      state forest moved region parents success head affectedHead).mpr back
    rw [same] at recorded
    exact absent ((recordedHeader_iff overlay head).mp recorded)
  · rintro ⟨affectedHead, reducible, noBack⟩
    refine ⟨affectedHead, reducible, ?_⟩
    intro record
    have recorded : recordedHeader result.overlay head = true := by
      rw [same]
      exact (recordedHeader_iff overlay head).mpr record
    exact noBack ((rehangRepair_affected_recorded_iff_back old current oldRegistered oldUnique registered
      state forest moved region parents success head affectedHead).mp recorded)


/-- The actual successful repair supplies all generic commit accounting premises. -/
theorem rehangRepair_commit_counts_exact (old current : CollapseInputs V)
    (oldRegistered : ∀ v, v ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ v, v ∈ current.vertices) (sameRegistry : current.vertices = old.vertices)
    (state : MaintainedState V) (forest : ForestExact old state) (exactCounts : CountsExact old.vertices state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun v => v ∈ moved))
    (parents : ∀ v, v ∉ moved → old.jungle.parent v = current.jungle.parent v)
    {result : RepairResult V} (success : rehangRepair old current oldRegistered oldUnique registered state forest moved region parents = some result) :
    CountsExact current.vertices (commitOverlay result.overlay result.demotions (fun h => current.edge h h) state) := by
  obtain ⟨overlay, _, same, demotions⟩ := rehangRepair_result old current oldRegistered oldUnique registered state forest moved region parents success
  have unique : current.vertices.Nodup := by rw [sameRegistry]; exact oldUnique
  have oldCounts : CountsExact current.vertices state := by rw [sameRegistry]; exact exactCounts
  have demoted : ∀ h, h ∈ result.demotions →
      state.types h = .reducible ∧ ¬ ∃ body, (some h, body) ∈ result.overlay.records := by
    intro h included
    rw [demotions, demotedHeaders_mem] at included
    rw [same]
    exact included.2
  apply commitOverlay_counts_exact current.vertices unique result.overlay result.demotions
    (fun h => current.edge h h) state oldCounts
  · exact fun _ _ h _ => registered h
  · exact rehangRepair_demotions_nodup old current oldRegistered oldUnique registered state forest moved region parents success
  · exact fun h _ => registered h
  · exact fun h included => (demoted h included).1
  · intro h included record recorded target
    apply (demoted h included).2
    cases record with
    | mk head body =>
      dsimp only at target
      subst head
      exact ⟨body, recorded⟩


/-- Any successful supplied order covering A records the same affected live headers from a lift-only clearing. -/
theorem repairStages_affected_recorded_iff_back (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (affected candidates : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial) (certified : AffectedTargetsCertified headers affected initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none)
    (coverage : ∀ head, head ∈ affected → head ∈ candidates)
    {result : Overlay V} (success : repairStages I registered headers candidates initial proper = some result)
    (head : V) (included : head ∈ affected) :
    recordedHeader result head = true ↔ ∃ source, I.edge source head = true ∧ staticBack I source head = true := by
  constructor
  · exact validated_record_has_back I headers result
      (repairStages_provenance I registered headers candidates initial initial proper
        (lastWriteExact_initial initial liftOnly) (validatedRealRecords_lift_only I headers initial liftOnly) success).2 head
  · rintro ⟨source, edge, back⟩
    exact repairStages_affected_back_recorded I registered headers affected candidates initial proper certified head included
      (coverage head included) source edge back success

/-- Demotion lists agree for arbitrary successful candidate orders covering A, including late descendants and repeats. -/
theorem repairStages_demotions_order_eq (I : CollapseInputs V) (registered : ∀ v, v ∈ I.vertices)
    (headers : V → Option V) (types : V → LoopType) (affected leftOrder rightOrder : List V) (initial : Overlay V)
    (proper : ProperEffective I.jungle headers initial) (certified : AffectedTargetsCertified headers affected initial)
    (liftOnly : ∀ record, record ∈ initial.records → record.1 = none)
    (leftCoverage : ∀ head, head ∈ affected → head ∈ leftOrder)
    (rightCoverage : ∀ head, head ∈ affected → head ∈ rightOrder)
    {left right : Overlay V}
    (leftSuccess : repairStages I registered headers leftOrder initial proper = some left)
    (rightSuccess : repairStages I registered headers rightOrder initial proper = some right) :
    demotedHeaders affected types left = demotedHeaders affected types right := by
  unfold demotedHeaders
  apply List.filter_congr
  intro head included
  have records : recordedHeader left head = recordedHeader right head := Bool.eq_iff_iff.mpr
    ((repairStages_affected_recorded_iff_back I registered headers affected leftOrder initial proper certified liftOnly
      leftCoverage leftSuccess head included).trans
      (repairStages_affected_recorded_iff_back I registered headers affected rightOrder initial proper certified liftOnly
        rightCoverage rightSuccess head included).symm)
  rw [records]

end LNF.Reducible
