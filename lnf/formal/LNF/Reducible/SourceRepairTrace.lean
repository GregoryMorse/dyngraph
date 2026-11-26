module

public import LNF.Reducible.SourceOverlayFrame
public import LNF.Reducible.RepairStructuralTrace

public section

/-! Literal repair chronology with source seed, pop and incoming orders.
Each source row stores its head, actual seed-validation prefix, pops and
partial incoming scans. Each envelope is computed before that query.
Repeated candidates, empty seedless rows and the final rejection remain.
The next proper-header proof is derived from the actual successful run.
Only ordinary physical adjacency/seed representations are premises. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceRepairTraceRun (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    (candidates : List V) → (overlay : Overlay V) → ProperEffective I.jungle headers overlay →
      List (Option V × List V × List V × List (V × List V × List V)) →
      List (Option V × List V) → Option (Overlay V) → Prop where
  | done (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
      SourceRepairTraceRun I registered headers incoming representation [] overlay proper [] [] (some overlay)
  | seedless {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {rows envelopes} {result} :
      I.vertices.any (repairSeeds I headers overlay proper head) ≠ true →
      SourceRepairTraceRun I registered headers incoming representation rest overlay proper rows envelopes result →
      SourceRepairTraceRun I registered headers incoming representation (head :: rest) overlay proper
        ((some head, [], [], []) :: rows) ((some head, []) :: envelopes) result
  | rejected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {seeds pops : List V}
      {scans : List (V × List V × List V)} :
      I.vertices.any (repairSeeds I headers overlay proper head) = true →
      seeds.Nodup →
      (∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true) →
      SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops scans none →
      SourceRepairTraceRun I registered headers incoming representation (head :: rest) overlay proper
        [(some head, (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1, pops, scans)]
        [(some head, repairStructuralBody I headers overlay proper head)] none
  | collected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {seeds pops body : List V}
      {scans : List (V × List V × List V)} {rows envelopes} {result}
      (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
      (unique : seeds.Nodup)
      (seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true)
      (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming seeds pops scans (some body)) :
      SourceRepairTraceRun I registered headers incoming representation rest (writeBody overlay head body)
        (sourceRepairRun_preserves_proper I registered headers overlay proper head incoming representation
          seeds seedRepresentation run body rfl) rows envelopes result →
      SourceRepairTraceRun I registered headers incoming representation (head :: rest) overlay proper
        ((some head, (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1, pops, scans) :: rows)
        ((some head, repairStructuralBody I headers overlay proper head) :: envelopes) result

theorem repairStructuralBody_heads_congr (I : CollapseInputs V) (headers : V → Option V)
    (left right : Overlay V) (leftProper : ProperEffective I.jungle headers left)
    (rightProper : ProperEffective I.jungle headers right) (same : left.heads = right.heads) (head : V) :
    repairStructuralBody I headers left leftProper head = repairStructuralBody I headers right rightProper head := by
  unfold repairStructuralBody
  rw [repairCollection_heads_congr I headers left right leftProper rightProper same head]

theorem sourceRepairTraceRun_reference (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result)
    (right : Overlay V) (rightProper : ProperEffective I.jungle headers right)
    (same : SourceOverlayEquivalent overlay right) :
    SourceOutcomeEquivalent result (repairStages I registered headers candidates right rightProper) ∧
      envelopes = (repairStructuralTrace I registered headers candidates right rightProper).1 := by
  induction run generalizing right with
  | done overlay proper => exact ⟨same, rfl⟩
  | @seedless head rest overlay proper rows envelopes result seedless tail ih =>
    have seedsEqual := repairSeeds_heads_congr I headers overlay right proper rightProper same.1 head
    have empty : I.vertices.any (repairSeeds I headers right rightProper head) ≠ true := by
      rw [← seedsEqual]
      exact seedless
    rw [repairStages, ite_eq_right empty,
      repairStructuralTrace_seedless I registered headers head rest right rightProper empty]
    have next := ih right rightProper same
    exact ⟨next.1, congrArg (List.cons (some head, [])) next.2⟩
  | @rejected head rest overlay proper seeds pops scans seeded unique seedRepresentation run =>
    have seedsEqual := repairSeeds_heads_congr I headers overlay right proper rightProper same.1 head
    have active : I.vertices.any (repairSeeds I headers right rightProper head) = true := by
      rw [← seedsEqual]
      exact seeded
    have failed := sourceRepairRun_reference_rejection I registered headers overlay proper head incoming
      representation seeds seedRepresentation run
    have collectionEqual := repairCollection_heads_congr I headers overlay right proper rightProper same.1 head
    rw [collectionEqual] at failed
    rw [repairStages_rejected I registered headers head rest right rightProper active failed,
      repairStructuralTrace_rejected I registered headers head rest right rightProper active failed]
    exact ⟨True.intro, congrArg (fun body => [(some head, body)])
      (repairStructuralBody_heads_congr I headers overlay right proper rightProper same.1 head)⟩
  | @collected head rest overlay proper seeds pops body scans rows envelopes result seeded unique seedRepresentation run tail ih =>
    have seedsEqual := repairSeeds_heads_congr I headers overlay right proper rightProper same.1 head
    have active : I.vertices.any (repairSeeds I headers right rightProper head) = true := by
      rw [← seedsEqual]
      exact seeded
    obtain ⟨canonical, accepted, members⟩ := sourceRepairRun_reference_success I registered headers overlay proper head
      incoming representation seeds seedRepresentation body run
    have collectionEqual := repairCollection_heads_congr I headers overlay right proper rightProper same.1 head
    rw [collectionEqual] at accepted
    have next := ih (writeBody right head canonical)
      (dynamic_collect_preserves_proper I registered headers right rightProper head accepted)
      (sourceOverlayEquivalent_write same head body canonical members)
    rw [repairStages_collected I registered headers head rest right rightProper active canonical accepted,
      repairStructuralTrace_collected I registered headers head rest right rightProper active canonical accepted]
    refine ⟨next.1, ?_⟩
    have envelopeEqual := repairStructuralBody_heads_congr I headers overlay right proper rightProper same.1 head
    have canonicalEnvelope := repairStructuralBody_success I registered headers right rightProper head accepted
    rw [envelopeEqual, ← canonicalEnvelope, next.2]

theorem sourceRepairTraceRun_same_initial (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    SourceOutcomeEquivalent result (repairStages I registered headers candidates overlay proper) ∧
      envelopes = (repairStructuralTrace I registered headers candidates overlay proper).1 :=
  sourceRepairTraceRun_reference I registered headers incoming representation run overlay proper (sourceOverlayEquivalent_refl overlay)

theorem sourceRepairTraceRun_acceptance (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    result.isSome = (repairStages I registered headers candidates overlay proper).isSome :=
  sourceOutcomeEquivalent_isSome (sourceRepairTraceRun_same_initial I registered headers incoming representation run).1

theorem sourceRepairTraceRun_exists (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (unique : I.vertices.Nodup) (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    ∃ rows envelopes result,
      SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result := by
  induction candidates generalizing overlay with
  | nil => exact ⟨[], [], some overlay, SourceRepairTraceRun.done overlay proper⟩
  | cons head rest ih =>
    by_cases seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · let seeds := I.vertices.filter (repairSeeds I headers overlay proper head)
      have seedUnique : seeds.Nodup := unique.filter _
      have seedRepresentation : ∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true := by
        intro key
        exact ⟨fun present => (List.mem_filter.mp present).2,
          fun active => List.mem_filter.mpr ⟨registered key, active⟩⟩
      obtain ⟨pops, scans, result, run⟩ := sourceCollectRun_exists
        (repairCollection I headers overlay proper head) registered incoming seeds
      cases result with
      | none => exact ⟨_, _, none, SourceRepairTraceRun.rejected seeded seedUnique seedRepresentation run⟩
      | some body =>
        obtain ⟨rows, envelopes, result, tail⟩ := ih (writeBody overlay head body)
          (sourceRepairRun_preserves_proper I registered headers overlay proper head incoming representation
            seeds seedRepresentation run body rfl)
        exact ⟨_, _, result, SourceRepairTraceRun.collected seeded seedUnique seedRepresentation run tail⟩
    · obtain ⟨rows, envelopes, result, tail⟩ := ih overlay proper
      exact ⟨_, _, result, SourceRepairTraceRun.seedless seeded tail⟩

theorem sourceRepairTraceRun_headings (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    rows.filterMap (fun row => row.1) = realRecordHeads envelopes := by
  induction run with
  | done => rfl
  | @seedless head rest overlay proper rows envelopes result empty tail ih =>
    exact congrArg (List.cons head) ih
  | rejected => rfl
  | @collected head rest overlay proper seeds pops body scans rows envelopes result seeded unique seedRepresentation run tail ih =>
    exact congrArg (List.cons head) ih

theorem sourceRepairTraceRun_candidate_prefix (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result) :
    ∃ remaining, rows.filterMap (fun row => row.1) ++ remaining = candidates := by
  rw [sourceRepairTraceRun_headings I registered headers incoming representation run,
    (sourceRepairTraceRun_same_initial I registered headers incoming representation run).2]
  exact repairStructuralTrace_candidate_prefix I registered headers candidates overlay proper

end LNF.Reducible
