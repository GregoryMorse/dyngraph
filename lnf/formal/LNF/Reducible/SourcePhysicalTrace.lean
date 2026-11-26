module

public import LNF.Reducible.SourceRehangTrace
public import LNF.Reducible.SourceSeedBuild

public section

/-! The chronological source repair uses physical predecessor-list seed
construction at every query. Each row carries the actual incoming slots,
the deduplicated lifted seed set, and a bounded header-climb witness.
Rows after a rejection are absent; repeated and seedless heads remain. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceRepairPhysicalTraceRun (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    (candidates : List V) → (overlay : Overlay V) → ProperEffective I.jungle headers overlay →
      List (Option V × List V × List V × List (V × List V × List V)) →
      List (Option V × List V) → List (Option V × List Nat) → Option (Overlay V) → Prop where
  | done (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
      SourceRepairPhysicalTraceRun I registered headers incoming representation [] overlay proper
        [] [] [] (some overlay)
  | seedless {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat}
      {rows envelopes walkRows result} :
      I.vertices.any (repairSeeds I headers overlay proper head) ≠ true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceRepairPhysicalTraceRun I registered headers incoming representation rest overlay proper
        rows envelopes walkRows result →
      SourceRepairPhysicalTraceRun I registered headers incoming representation
        (head :: rest) overlay proper
        ((some head, [], [], []) :: rows) ((some head, []) :: envelopes)
        ((some head, steps) :: walkRows) result
  | rejected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat} {pops : List V}
      {scans : List (V × List V × List V)} :
      I.vertices.any (repairSeeds I headers overlay proper head) = true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceCollectRun (repairCollection I headers overlay proper head) incoming
        (sourceRepairSeedBuild I headers overlay proper head (incoming head)) pops scans none →
      SourceRepairPhysicalTraceRun I registered headers incoming representation
        (head :: rest) overlay proper
        [(some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1, pops, scans)]
        [(some head, repairStructuralBody I headers overlay proper head)]
        [(some head, steps)] none
  | collected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat} {pops body : List V}
      {scans : List (V × List V × List V)} {rows envelopes walkRows result}
      (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
      (walks : SourceSeedWalks I headers overlay proper head (incoming head) steps)
      (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming
        (sourceRepairSeedBuild I headers overlay proper head (incoming head)) pops scans (some body)) :
      SourceRepairPhysicalTraceRun I registered headers incoming representation rest
        (writeBody overlay head body)
        (sourceRepairRun_preserves_proper I registered headers overlay proper head incoming representation
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))
          (sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation)
          run body rfl) rows envelopes walkRows result →
      SourceRepairPhysicalTraceRun I registered headers incoming representation
        (head :: rest) overlay proper
        ((some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1, pops, scans) :: rows)
        ((some head, repairStructuralBody I headers overlay proper head) :: envelopes)
        ((some head, steps) :: walkRows) result

theorem sourceRepairPhysicalTraceRun_source (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)}
    {result : Option (Overlay V)}
    (run : SourceRepairPhysicalTraceRun I registered headers incoming representation candidates
      overlay proper rows envelopes walkRows result) :
    SourceRepairTraceRun I registered headers incoming representation candidates
      overlay proper rows envelopes result := by
  induction run with
  | done overlay proper => exact SourceRepairTraceRun.done overlay proper
  | seedless empty _ tail ih => exact SourceRepairTraceRun.seedless empty ih
  | @rejected head rest overlay proper steps pops scans active walks collection =>
    exact SourceRepairTraceRun.rejected active
      (sourceRepairSeedBuild_nodup I headers overlay proper head (incoming head))
      (sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation)
      collection
  | @collected head rest overlay proper steps pops body scans rows envelopes walkRows result active walks collection tail ih =>
    exact SourceRepairTraceRun.collected active
      (sourceRepairSeedBuild_nodup I headers overlay proper head (incoming head))
      (sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation)
      collection ih

theorem sourceRepairPhysicalTraceRun_exists (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (candidates : List V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
    ∃ rows envelopes walkRows result,
      SourceRepairPhysicalTraceRun I registered headers incoming representation candidates
        overlay proper rows envelopes walkRows result := by
  induction candidates generalizing overlay with
  | nil => exact ⟨[], [], [], some overlay, SourceRepairPhysicalTraceRun.done overlay proper⟩
  | cons head rest ih =>
    obtain ⟨steps, walks, _⟩ := sourceSeedWalks_exists I registered headers overlay proper head (incoming head)
    by_cases active : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · let seeds := sourceRepairSeedBuild I headers overlay proper head (incoming head)
      obtain ⟨pops, scans, outcome, collection⟩ := sourceCollectRun_exists
        (repairCollection I headers overlay proper head) registered incoming seeds
      cases outcome with
      | none =>
        exact ⟨_, _, _, none, SourceRepairPhysicalTraceRun.rejected active walks collection⟩
      | some body =>
        obtain ⟨rows, envelopes, walkRows, result, tail⟩ := ih (writeBody overlay head body)
          (sourceRepairRun_preserves_proper I registered headers overlay proper head incoming representation
            seeds (sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation)
            collection body rfl)
        exact ⟨_, _, _, result, SourceRepairPhysicalTraceRun.collected active walks collection tail⟩
    · obtain ⟨rows, envelopes, walkRows, result, tail⟩ := ih overlay proper
      exact ⟨_, _, _, result, SourceRepairPhysicalTraceRun.seedless active walks tail⟩

def sourceRepairRawSeedSlots (incoming : V → List V)
    (walkRows : List (Option V × List Nat)) : Nat :=
  vertexWeightSum (fun row => match row.1 with | none => 0 | some head => (incoming head).length) walkRows

def sourceRepairSeedClimbWork (walkRows : List (Option V × List Nat)) : Nat :=
  vertexWeightSum (fun row => 2 * vertexWeightSum (fun count => count + 1) row.2) walkRows

theorem sourceRepairPhysicalTraceRun_seed_cost (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)}
    {result : Option (Overlay V)}
    (run : SourceRepairPhysicalTraceRun I registered headers incoming representation candidates
      overlay proper rows envelopes walkRows result) :
    sourceRepairRawSeedSlots incoming walkRows ≤ sourceRepairHeadWork I rows ∧
    sourceRepairSeedClimbWork walkRows ≤
      2 * sourceRepairHeadWork I rows * jungleDepth I.jungle I.vertices := by
  induction run with
  | done => simp [sourceRepairRawSeedSlots, sourceRepairSeedClimbWork, sourceRepairHeadWork,
      vertexWeightSum]
  | @seedless head rest overlay proper steps rows envelopes walkRows result empty walks tail ih =>
    have slots := sourceRepairIncoming_length_le_degree I registered head incoming (unique head) representation
    have climbs := sourceSeedWalks_degree_budget I registered headers overlay proper head incoming (unique head)
      representation walks
    simp only [sourceRepairRawSeedSlots, sourceRepairSeedClimbWork, sourceRepairHeadWork,
      vertexWeightSum_cons, Nat.add_mul, Nat.mul_add] at *
    exact ⟨by omega, by omega⟩
  | @rejected head rest overlay proper steps pops scans active walks collection =>
    have slots := sourceRepairIncoming_length_le_degree I registered head incoming (unique head) representation
    have climbs := sourceSeedWalks_degree_budget I registered headers overlay proper head incoming (unique head)
      representation walks
    simpa only [sourceRepairRawSeedSlots, sourceRepairSeedClimbWork, sourceRepairHeadWork,
      vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero] using And.intro slots climbs
  | @collected head rest overlay proper steps pops body scans rows envelopes walkRows result active walks collection tail ih =>
    have slots := sourceRepairIncoming_length_le_degree I registered head incoming (unique head) representation
    have climbs := sourceSeedWalks_degree_budget I registered headers overlay proper head incoming (unique head)
      representation walks
    simp only [sourceRepairRawSeedSlots, sourceRepairSeedClimbWork, sourceRepairHeadWork,
      vertexWeightSum_cons, Nat.add_mul, Nat.mul_add] at *
    exact ⟨by omega, by omega⟩

@[expose] def SourceRehangPhysicalTraceRun (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (rows : List (Option V × List V × List V × List (V × List V × List V)))
    (envelopes : List (Option V × List V)) (walkRows : List (Option V × List Nat))
    (result : Option (Overlay V)) : Prop :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  SourceRepairPhysicalTraceRun current registered state.headers incoming representation
    candidates overlay proper rows envelopes walkRows result

theorem sourceRehangPhysicalTraceRun_exists (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true) :
    ∃ rows envelopes walkRows result,
      SourceRehangPhysicalTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation rows envelopes walkRows result := by
  unfold SourceRehangPhysicalTraceRun
  exact sourceRepairPhysicalTraceRun_exists current registered state.headers incoming representation _ _ _

theorem sourceRehangPhysicalTraceRun_source (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)}
    {result : Option (Overlay V)}
    (run : SourceRehangPhysicalTraceRun old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation rows envelopes walkRows result) :
    SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result := by
  unfold SourceRehangPhysicalTraceRun at run
  exact sourceRepairPhysicalTraceRun_source current registered state.headers incoming representation run

theorem sourceRehangPhysicalTraceRun_reference (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)}
    {result : Option (Overlay V)}
    (run : SourceRehangPhysicalTraceRun old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation rows envelopes walkRows result) :
    SourceOutcomeEquivalent result
      (rehangStages old current oldRegistered oldUnique registered state forest moved region parents) ∧
    envelopes = (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ∧
    (∃ remaining, rows.filterMap (fun row => row.1) ++ remaining =
      repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) := by
  have source := sourceRehangPhysicalTraceRun_source old current oldRegistered oldUnique registered
    state forest moved region parents incoming representation run
  have same := sourceRehangTraceRun_reference old current oldRegistered oldUnique registered
    state forest moved region parents incoming representation source
  exact ⟨same.1, same.2,
    sourceRehangTraceRun_candidate_prefix old current oldRegistered oldUnique registered
      state forest moved region parents incoming representation source⟩

theorem sourceRehangPhysicalTraceRun_seed_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)}
    {result : Option (Overlay V)}
    (run : SourceRehangPhysicalTraceRun old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation rows envelopes walkRows result) :
    sourceRepairRawSeedSlots incoming walkRows ≤ 2 * edgeCount current ∧
    sourceRepairSeedClimbWork walkRows ≤
      4 * edgeCount current * jungleDepth current.jungle current.vertices := by
  have cost : sourceRepairRawSeedSlots incoming walkRows ≤ sourceRepairHeadWork current rows ∧
      sourceRepairSeedClimbWork walkRows ≤
        2 * sourceRepairHeadWork current rows * jungleDepth current.jungle current.vertices := by
    unfold SourceRehangPhysicalTraceRun at run
    exact sourceRepairPhysicalTraceRun_seed_cost current registered state.headers incoming representation unique run
  have source := sourceRehangPhysicalTraceRun_source old current oldRegistered oldUnique registered
    state forest moved region parents incoming representation run
  have heads := sourceRepairTraceRun_head_work current registered state.headers incoming representation source
  rw [(sourceRehangTraceRun_reference old current oldRegistered oldUnique registered state forest
    moved region parents incoming representation source).2] at heads
  have structural := rehangStructuralTrace_seed_degree_le_twice_edges old current oldRegistered
    oldUnique registered state forest moved region parents
  have headBound : sourceRepairHeadWork current rows ≤ 2 * edgeCount current := by
    rw [heads]
    simpa only [degreeWork, vertexWeightSum] using structural
  constructor
  · exact Nat.le_trans cost.1 headBound
  · have weighted := Nat.mul_le_mul_right (jungleDepth current.jungle current.vertices)
      (Nat.mul_le_mul_left 2 headBound)
    have total := Nat.le_trans cost.2 weighted
    have coeff : 2 * (2 * edgeCount current) = 4 * edgeCount current := by omega
    simpa only [coeff] using total

end LNF.Reducible
