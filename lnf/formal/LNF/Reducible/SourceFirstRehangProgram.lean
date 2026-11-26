module

public import LNF.Reducible.SourceDemotionProgram

public section

/-! Both literal first-rehang phases and the final return. Parent-set
construction/seen initialization occur only after recomputation succeeds;
the root cursor interleaves queries and parent reads, and final demotion
enumeration occurs only after the entire cursor succeeds. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceFirstRehangEvent (V : Type u) where
  | preparation : SourcePreparationEvent V → SourceFirstRehangEvent V
  | candidate : SourceCandidateEvent V → SourceFirstRehangEvent V
  | query : SourceRepairEvent V → SourceFirstRehangEvent V
  | parent : SourceParentEvent V → SourceFirstRehangEvent V
  | root : SourceRootEvent V → SourceFirstRehangEvent V
  | demotion : SourceDemotionEvent V → SourceFirstRehangEvent V
  | firstQuerySlot : SourceFirstRehangEvent V
  | createSeen : SourceFirstRehangEvent V
  | rejectReturn : SourceFirstRehangEvent V

def sourceFirstQueryEvents (queries : List (List (SourceRepairEvent V))) : List (SourceFirstRehangEvent V) :=
  queries.flatMap (fun row => [.firstQuerySlot] ++ row.map .query)

def sourceRootQueryEvents (queries : List (List (SourceRepairEvent V))) : List (SourceFirstRehangEvent V) :=
  queries.flatMap (fun row => row.map .query)

def sourceFirstRehangFinish (affected : List V) (types : V → LoopType) (overlay : Overlay V) : RepairResult V :=
  ⟨overlay, (sourceDemotionProgram affected types overlay).1⟩

def sourceFirstRehangFinishEvents (affected : List V) (types : V → LoopType) :
    Option (Overlay V) → List (SourceFirstRehangEvent V)
  | none => []
  | some overlay => (sourceDemotionProgram affected types overlay).2.map .demotion

inductive SourceFirstRehangProgramRun (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (types : V → LoopType) (moved affected : List V) (lookup : V → Option (Option (Option V)))
    (starts : List (Option V)) (sorted : List V) :
    (overlay : Overlay V) → ProperEffective I.jungle headers overlay → SourceQueryRows V → SourceQueryEnvelopes V →
      Option (RepairResult V) → List (List (SourceRepairEvent V)) → List (SourceFirstRehangEvent V) → Prop where
  | firstRejected {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay} {rows envelopes queries} :
      SourceRepairProgramRun I registered headers incoming representation (List.replicate sorted.length true) sorted
        overlay proper rows envelopes none queries →
      SourceFirstRehangProgramRun I registered headers incoming representation types moved affected lookup starts sorted
        overlay proper rows envelopes none queries (sourceFirstQueryEvents queries ++ [.rejectReturn])
  | rootsReached {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay} {middle : Overlay V}
      {firstRows firstEnv firstQueries rows envelopes result queries controls}
      (first : SourceRepairProgramRun I registered headers incoming representation (List.replicate sorted.length true) sorted
        overlay proper firstRows firstEnv (some middle) firstQueries) :
      SourceRootQueryProgramRun I registered headers incoming representation (.parents starts) [] middle
        (sourceRepairProgramRun_result_proper I registered headers incoming representation first middle rfl)
        rows envelopes result queries controls →
      SourceFirstRehangProgramRun I registered headers incoming representation types moved affected lookup starts sorted
        overlay proper (firstRows ++ rows) (firstEnv ++ envelopes) (result.map (sourceFirstRehangFinish affected types))
        (firstQueries ++ queries)
        (sourceFirstQueryEvents firstQueries ++ (sourceParentsProgram lookup moved).2.map .parent ++ [.createSeen] ++
          controls.map .root ++ sourceRootQueryEvents queries ++ sourceFirstRehangFinishEvents affected types result)

theorem sourceFirstRehangProgramRun_exists (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (types : V → LoopType) (moved affected : List V) (lookup : V → Option (Option (Option V)))
    (starts : List (Option V)) (sorted : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    ∃ rows envelopes result queries events,
      SourceFirstRehangProgramRun I registered headers incoming representation types moved affected lookup starts sorted
        overlay proper rows envelopes result queries events := by
  obtain ⟨firstRows, firstEnv, outcome, firstQueries, first⟩ := sourceRepairProgramRun_generic_exists I registered headers incoming representation
    (List.replicate sorted.length true) sorted (by simp) overlay proper
  cases outcome with
  | none => exact ⟨_, _, _, _, _, SourceFirstRehangProgramRun.firstRejected first⟩
  | some middle =>
    obtain ⟨rows, envelopes, result, queries, controls, roots⟩ := sourceRootQueryProgramRun_exists I registered headers incoming representation
      (.parents starts) [] middle (sourceRepairProgramRun_result_proper I registered headers incoming representation first middle rfl)
    exact ⟨_, _, _, _, _, SourceFirstRehangProgramRun.rootsReached first roots⟩

theorem sourceFirstRehangProgramRun_queries (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (types : V → LoopType) (moved affected : List V) (lookup : V → Option (Option (Option V)))
    (starts : List (Option V)) (sorted : List V)
    {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (RepairResult V)}
    {queries : List (List (SourceRepairEvent V))} {events : List (SourceFirstRehangEvent V)}
    (run : SourceFirstRehangProgramRun I registered headers incoming representation types moved affected lookup starts sorted
      overlay proper rows envelopes result queries events) :
    SourceRepairProgramRun I registered headers incoming representation
      (List.replicate sorted.length true ++ List.replicate (sourceRootCursorQueries I.jungle (.parents starts) []).length false)
      (sorted ++ sourceRootCursorQueries I.jungle (.parents starts) []) overlay proper rows envelopes (result.map RepairResult.overlay) queries := by
  cases run with
  | firstRejected first =>
    exact sourceRepairProgramRun_rejected_append I registered headers incoming representation first rfl _ _
  | @rootsReached middle firstRows firstEnv firstQueries rows envelopes result queries controls first roots =>
    have flattened := sourceRootQueryProgramRun_queries I registered headers incoming representation roots
    have combined := sourceRepairProgramRun_append I registered headers incoming representation first rfl flattened
    cases result <;> simpa only [Option.map, sourceFirstRehangFinish] using combined

theorem sourcePreparedFirstRehangProgram_exists (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (lookup : V → Option (Option (Option V))) (parentRepresentation : SourceParentDictionary current.jungle lookup)
    (starts : List (Option V)) (parentEnumeration : starts.Perm (sourceParentsProgram lookup moved).1)
    (input sorted : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input sorted) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∃ (proper : ProperEffective current.jungle state.headers prepared.overlay), ∃ rows envelopes result queries events,
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events ∧
      sorted = recomputeCandidates current.jungle old.vertices moved
        (affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved) ∧
      (sourceRootCursorQueries current.jungle (.parents starts) []).Perm (reattachmentCandidates current.jungle old.vertices moved) := by
  dsimp only
  have proper := sourceMaintainedPreparationProgram_proper old current oldRegistered oldUnique state forest moved region parents keys keyRepresentation
  obtain ⟨rows, envelopes, result, queries, events, run⟩ := sourceFirstRehangProgramRun_exists current registered state.headers incoming representation state.types moved
    (sourcePreparationProgram old.jungle current.jungle state.headers _ state.types moved keys).affected lookup starts sorted _ proper
  refine ⟨proper, rows, envelopes, result, queries, events, run, ?_, ?_⟩
  · exact sourcePreparedCandidateProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation input sorted enumeration sorting
  · exact sourceRootCursorQueries_represents current.jungle lookup parentRepresentation old.vertices moved oldRegistered oldUnique starts parentEnumeration

theorem sourceFirstQueryEvents_work (queries : List (List (SourceRepairEvent V))) :
    (sourceFirstQueryEvents queries).length = queries.length + sourceRepairProgramTotal queries := by
  induction queries with
  | nil => rfl
  | cons row rest ih =>
    simp only [sourceFirstQueryEvents, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, List.length_nil, sourceRepairProgramTotal, vertexWeightSum_cons] at *
    omega

theorem sourceRootQueryEvents_work (queries : List (List (SourceRepairEvent V))) :
    (sourceRootQueryEvents queries).length = sourceRepairProgramTotal queries := by
  induction queries with
  | nil => rfl
  | cons row rest ih =>
    simp only [sourceRootQueryEvents, List.flatMap_cons, List.length_append, List.length_map,
      sourceRepairProgramTotal, vertexWeightSum_cons] at *
    omega

theorem sourceRepairProgramRun_record_count (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {queries : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result queries)
    (final : Overlay V) (success : result = some final) : final.records.length ≤ overlay.records.length + rows.length := by
  induction run with
  | done overlay proper => have same := Option.some.inj success; subst final; simp
  | seedless _ _ _ _ _ _ ih => have bound := ih success; simp only [List.length_cons]; omega
  | rejected => cases success
  | collected _ _ _ _ _ _ _ ih =>
    have bound := ih success
    simp only [writeBody, List.length_append, List.length_cons, List.length_nil] at bound
    simp only [List.length_cons]
    omega

theorem sourceFirstRehangProgramRun_final (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (types : V → LoopType) (moved affected : List V) (lookup : V → Option (Option (Option V)))
    (starts : List (Option V)) (sorted : List V)
    {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (RepairResult V)}
    {queries : List (List (SourceRepairEvent V))} {events : List (SourceFirstRehangEvent V)}
    (run : SourceFirstRehangProgramRun I registered headers incoming representation types moved affected lookup starts sorted
      overlay proper rows envelopes result queries events)
    (final : RepairResult V) (success : result = some final) :
    final.demotions = demotedHeaders affected types final.overlay := by
  cases run with
  | firstRejected => cases success
  | @rootsReached middle firstRows firstEnv firstQueries rows envelopes result queries controls first roots =>
    cases result with
    | none => cases success
    | some finalOverlay =>
      have same := Option.some.inj success
      subst final
      exact sourceDemotionProgram_value affected types finalOverlay

theorem sourceFirstRehangProgramRun_work (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (types : V → LoopType) (moved affected : List V) (lookup : V → Option (Option (Option V)))
    (starts : List (Option V)) (sorted : List V)
    {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (RepairResult V)}
    {queries : List (List (SourceRepairEvent V))} {events : List (SourceFirstRehangEvent V)}
    (run : SourceFirstRehangProgramRun I registered headers incoming representation types moved affected lookup starts sorted
      overlay proper rows envelopes result queries events) :
    events.length ≤ sourceRepairProgramTotal queries + 14 + 5 * moved.length + 5 * starts.length +
      5 * sorted.length + 11 * (sourceRootCursorQueries I.jungle (.parents starts) []).length +
      6 * affected.length + 4 * overlay.records.length := by
  cases run with
  | firstRejected first =>
    have rows := sourceRepairProgramRun_rows I registered headers incoming representation first
    simp only [List.length_append, sourceFirstQueryEvents_work, List.length_cons, List.length_nil]
    omega
  | @rootsReached middle firstRows firstEnv firstQueries rows envelopes result queries controls first roots =>
    have firstRowsBound := sourceRepairProgramRun_rows I registered headers incoming representation first
    have rootProgram := sourceRootQueryProgramRun_queries I registered headers incoming representation roots
    have rootRowsBound := sourceRepairProgramRun_rows I registered headers incoming representation rootProgram
    have parents := sourceParentsProgram_work lookup moved
    have control := sourceRootQueryProgramRun_control_work I registered headers incoming representation roots
    simp only [sourceRootControlAllowance] at control
    have firstRecords := sourceRepairProgramRun_record_count I registered headers incoming representation first middle rfl
    cases result with
    | none =>
      simp only [sourceFirstRehangFinishEvents, List.length_append, List.length_map, sourceFirstQueryEvents_work,
        sourceRootQueryEvents_work, List.length_cons, List.length_nil, sourceRepairProgramTotal, vertexWeightSum_append]
      omega
    | some final =>
      have records := sourceRepairProgramRun_record_count I registered headers incoming representation rootProgram final rfl
      have finish := sourceDemotionProgram_work affected types final
      simp only [sourceFirstRehangFinishEvents, List.length_append, List.length_map, sourceFirstQueryEvents_work,
        sourceRootQueryEvents_work, List.length_cons, List.length_nil, sourceRepairProgramTotal, vertexWeightSum_append]
      omega

end LNF.Reducible
