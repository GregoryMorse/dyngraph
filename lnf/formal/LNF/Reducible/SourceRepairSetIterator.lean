module

public import LNF.Reducible.SourceIncomingSetIterator
public import LNF.Reducible.SourceFirstRehangDeletionWork

public section

/-! Iterator annotations of the SAME chronological source repair. Each
query first completely iterates its raw predecessor set for the seed
comprehension; the collector retains all partial predecessor scans.
Only these predecessor iterations are counted here. Intermediate seed,
body/worklist/affected sets, hash probes and other runtime remain open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

abbrev SourceSetQueryScans (V : Type u) := List (PythonSetScan V × List (PythonSetScan V))

@[expose] def sourceSetQuerySlots (physical : SourceSetQueryScans V) : Nat :=
  vertexWeightSum (fun query => query.1.inspected + sourceSetScanSlots query.2) physical

inductive SourceSetRepairTraceRun (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (tables : V → List (PythonSetSlot V))
    (representation : ∀ node source, source ∈ sourceSetIncoming tables node ↔ I.edge source node = true) :
    (candidates : List V) → (overlay : Overlay V) → ProperEffective I.jungle headers overlay →
      SourceQueryRows V → SourceQueryEnvelopes V → Option (Overlay V) → SourceSetQueryScans V → Prop where
  | done (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
      SourceSetRepairTraceRun I registered headers tables representation [] overlay proper [] [] (some overlay) []
  | seedless {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {rows envelopes} {result} {physical} :
      I.vertices.any (repairSeeds I headers overlay proper head) ≠ true →
      SourceSetRepairTraceRun I registered headers tables representation rest overlay proper rows envelopes result physical →
      SourceSetRepairTraceRun I registered headers tables representation (head :: rest) overlay proper
        ((some head, [], [], []) :: rows) ((some head, []) :: envelopes) result
        ((pythonSetFullScan (tables head), []) :: physical)
  | rejected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {seeds pops : List V}
      {scans : List (V × List V × List V)} {physical : List (PythonSetScan V)} :
      I.vertices.any (repairSeeds I headers overlay proper head) = true →
      seeds.Nodup →
      (∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true) →
      SourceSetCollectRun (repairCollection I headers overlay proper head) tables seeds pops scans none physical →
      SourceSetRepairTraceRun I registered headers tables representation (head :: rest) overlay proper
        [(some head, (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1, pops, scans)]
        [(some head, repairStructuralBody I headers overlay proper head)] none [(pythonSetFullScan (tables head), physical)]
  | collected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {seeds pops body : List V}
      {scans : List (V × List V × List V)} {rows envelopes} {result} {queryPhysical : List (PythonSetScan V)} {physical}
      (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
      (unique : seeds.Nodup)
      (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
      (run : SourceSetCollectRun (repairCollection I headers overlay proper head) tables seeds pops scans (some body) queryPhysical) :
      SourceSetRepairTraceRun I registered headers tables representation rest (writeBody overlay head body)
        (sourceRepairRun_preserves_proper I registered headers overlay proper head (sourceSetIncoming tables) representation
          seeds seedRepresentation (sourceSetCollectRun_source _ tables seeds run) body rfl) rows envelopes result physical →
      SourceSetRepairTraceRun I registered headers tables representation (head :: rest) overlay proper
        ((some head, (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1, pops, scans) :: rows)
        ((some head, repairStructuralBody I headers overlay proper head) :: envelopes) result
        ((pythonSetFullScan (tables head), queryPhysical) :: physical)

theorem sourceRepairTraceRun_setIterator (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (tables : V → List (PythonSetSlot V))
    (representation : ∀ node source, source ∈ sourceSetIncoming tables node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers (sourceSetIncoming tables) representation candidates overlay proper rows envelopes result) :
    ∃ physical, SourceSetRepairTraceRun I registered headers tables representation candidates overlay proper rows envelopes result physical := by
  induction run with
  | done overlay proper => exact ⟨[], .done overlay proper⟩
  | seedless empty tail ih =>
    obtain ⟨physical, annotated⟩ := ih
    exact ⟨_, .seedless empty annotated⟩
  | rejected seeded unique seedRepresentation run =>
    obtain ⟨physical, annotated⟩ := sourceCollectRun_setIterator _ tables _ run
    exact ⟨_, .rejected seeded unique seedRepresentation annotated⟩
  | collected seeded unique seedRepresentation run tail ih =>
    obtain ⟨queryPhysical, annotated⟩ := sourceCollectRun_setIterator _ tables _ run
    obtain ⟨physical, continuation⟩ := ih
    exact ⟨_, .collected seeded unique seedRepresentation annotated continuation⟩

theorem sourceSetRepairTraceRun_source (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (tables : V → List (PythonSetSlot V))
    (representation : ∀ node source, source ∈ sourceSetIncoming tables node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)} {physical : SourceSetQueryScans V}
    (run : SourceSetRepairTraceRun I registered headers tables representation candidates overlay proper rows envelopes result physical) :
    SourceRepairTraceRun I registered headers (sourceSetIncoming tables) representation candidates overlay proper rows envelopes result := by
  induction run with
  | done overlay proper => exact .done overlay proper
  | seedless empty tail ih => exact .seedless empty ih
  | rejected seeded unique seedRepresentation run =>
    exact .rejected seeded unique seedRepresentation (sourceSetCollectRun_source _ tables _ run)
  | collected seeded unique seedRepresentation run tail ih =>
    exact .collected seeded unique seedRepresentation (sourceSetCollectRun_source _ tables _ run) ih

theorem sourceSetRepairTraceRun_slots (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (tables : V → List (PythonSetSlot V))
    (representation : ∀ node source, source ∈ sourceSetIncoming tables node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)} {physical : SourceSetQueryScans V}
    (run : SourceSetRepairTraceRun I registered headers tables representation candidates overlay proper rows envelopes result physical) :
    sourceSetQuerySlots physical ≤ vertexWeightSum (sourceSetCapacity tables) (realRecordHeads envelopes) +
      closureRecordWork (sourceSetCapacity tables) envelopes := by
  induction run with
  | done => exact Nat.le_refl 0
  | @seedless head rest overlay proper rows envelopes result physical empty tail ih =>
    have full := (pythonSetFullScan_value (tables head)).2.1
    simp only [sourceSetQuerySlots, vertexWeightSum_cons, sourceSetScanSlots, vertexWeightSum_nil,
      Nat.add_zero, realRecordHeads, List.filterMap_cons, List.filterMap_nil, closureRecordWork,
      full] at *
    change sourceSetCapacity tables head + _ ≤ sourceSetCapacity tables head + _ + _
    dsimp only [sourceSetCapacity] at *
    omega
  | @rejected head rest overlay proper seeds pops scans physical seeded unique seedRepresentation run =>
    have scanned := (sourceSetCollectRun_work _ tables seeds run).1
    have captured := sourceCollectRun_structural_weight _ registered (sourceSetIncoming tables) representation seeds seedRepresentation
      (sourceSetCollectRun_source _ tables seeds run) (sourceSetCapacity tables)
    have full := (pythonSetFullScan_value (tables head)).2.1
    have bound : sourceSetScanSlots physical ≤ vertexWeightSum (sourceSetCapacity tables) (repairStructuralBody I headers overlay proper head) :=
      Nat.le_trans scanned captured
    simpa only [sourceSetQuerySlots, vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero,
      realRecordHeads, List.filterMap_cons, List.filterMap_nil, closureRecordWork, full, sourceSetCapacity] using
      Nat.add_le_add_left bound (tables head).length
  | @collected head rest overlay proper seeds pops body scans rows envelopes result queryPhysical physical seeded unique seedRepresentation run tail ih =>
    have scanned := (sourceSetCollectRun_work _ tables seeds run).1
    have captured := sourceCollectRun_structural_weight _ registered (sourceSetIncoming tables) representation seeds seedRepresentation
      (sourceSetCollectRun_source _ tables seeds run) (sourceSetCapacity tables)
    have full := (pythonSetFullScan_value (tables head)).2.1
    have bound : sourceSetScanSlots queryPhysical ≤ vertexWeightSum (sourceSetCapacity tables) (repairStructuralBody I headers overlay proper head) :=
      Nat.le_trans scanned captured
    simp only [sourceSetQuerySlots, vertexWeightSum_cons, realRecordHeads, List.filterMap_cons,
      closureRecordWork, full] at *
    dsimp only [sourceSetCapacity] at *
    omega

theorem sourceFirstRehangProgramRun_weighted_heads (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (lookup : V → Option (Option (Option V))) (starts : List (Option V)) (input sorted : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input sorted) (weight : V → Nat) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay)
      (rows : SourceQueryRows V) (envelopes : SourceQueryEnvelopes V) (result : Option (RepairResult V))
      (queries : List (List (SourceRepairEvent V))) (events : List (SourceFirstRehangEvent V)),
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events →
      vertexWeightSum weight (realRecordHeads envelopes) ≤ 2 * vertexWeightSum weight current.vertices := by
  dsimp only
  intro proper rows envelopes result queries events run
  have program := sourceFirstRehangProgramRun_queries current registered state.headers incoming representation state.types moved _ lookup starts sorted run
  have source := sourceRepairProgramRun_source current registered state.headers incoming representation program
  obtain ⟨remaining, queryPrefix⟩ := sourceRepairTraceRun_candidate_prefix current registered state.headers incoming representation source
  rw [sourceRepairTraceRun_headings current registered state.headers incoming representation source] at queryPrefix
  have order := sourcePreparedCandidateProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation input sorted enumeration sorting
  change sorted = _ at order
  have firstUnique : sorted.Nodup := by
    rw [order]
    exact recomputeCandidates_nodup current.jungle old.vertices moved _ oldUnique
  have first := vertexWeightSum_le_of_nodup_subset weight firstUnique (fun node _ => registered node)
  have roots := vertexWeightSum_le_of_nodup_subset weight (sourceRootCursorQueries_nodup current.jungle starts) (fun node _ => registered node)
  have budget : vertexWeightSum weight (realRecordHeads envelopes) ≤
      vertexWeightSum weight (sorted ++ sourceRootCursorQueries current.jungle (.parents starts) []) := by
    rw [← queryPrefix, vertexWeightSum_append]
    exact Nat.le_add_right _ _
  rw [vertexWeightSum_append] at budget
  omega

end LNF.Reducible
