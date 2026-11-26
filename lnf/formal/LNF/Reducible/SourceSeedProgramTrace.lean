module

public import LNF.Reducible.SourceSeedProgram
public import LNF.Reducible.SourcePhysicalTrace

public section

/-! Operation records decorate the SAME physical repair chronology.
Each record is computed from its query's actual before-overlay and a
legal enumeration of the intermediate set. Phase flags retain the two
literal filters. Collector seed permutation preserves all pops, partial
scans, writes and the final result. Hash probe costs remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure SeedProgramRecord (V : Type u) where
  head : V
  excludeHead : Bool
  raw : List V
  intermediate : List V
  seeds : List V
  events : List (SourceSeedEvent V)
  charge : Nat

@[expose] def sourceSeedProgramRecord (I : CollapseInputs V) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (sources order : List V) (excludeHead : Bool) : SeedProgramRecord V :=
  let program := sourceSeedProgram I headers overlay proper head sources order excludeHead
  ⟨head, excludeHead, sources, order, program.1, program.2,
    sourceSeedEventsWork (sourceQueryInspections I headers overlay proper head) program.2⟩

def sourceSeedProgramTotal (records : List (SeedProgramRecord V)) : Nat :=
  vertexWeightSum (fun record => record.charge) records

theorem sourceSeedProgramRecord_work (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : (incoming head).Nodup) (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (excludeHead : Bool) {steps : List Nat}
    (walks : SourceSeedWalks I headers overlay proper head (incoming head) steps) :
    (sourceSeedProgramRecord I headers overlay proper head (incoming head) order excludeHead).charge ≤
      5 + 14 * inDegree I head + 2 * inDegree I head * jungleDepth I.jungle I.vertices := by
  have work := sourceSeedProgram_walk_work I headers overlay proper head (incoming head) order excludeHead enumeration walks
  have slots := sourceRepairIncoming_length_le_degree I registered head incoming unique representation
  have climbs := sourceSeedWalks_degree_budget I registered headers overlay proper head incoming unique representation walks
  change _ ≤ _ at work
  change sourceSeedEventsWork (sourceQueryInspections I headers overlay proper head)
    (sourceSeedProgram I headers overlay proper head (incoming head) order excludeHead).2 ≤ _
  omega

inductive SourceSeedProgramDecoration (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    List Bool → (candidates : List V) → (overlay : Overlay V) → ProperEffective I.jungle headers overlay →
      List (Option V × List V × List V × List (V × List V × List V)) →
      List (Option V × List V) → List (Option V × List Nat) → Option (Overlay V) →
      List (SeedProgramRecord V) → Prop where
  | done (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
      SourceSeedProgramDecoration I registered headers incoming representation [] [] overlay proper
        [] [] [] (some overlay) []
  | seedless {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat}
      {rows envelopes walkRows result records} (flag : Bool) {flags : List Bool} (order : List V) :
      order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1 →
      I.vertices.any (repairSeeds I headers overlay proper head) ≠ true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceSeedProgramDecoration I registered headers incoming representation flags rest overlay proper
        rows envelopes walkRows result records →
      SourceSeedProgramDecoration I registered headers incoming representation (flag :: flags)
        (head :: rest) overlay proper ((some head, [], [], []) :: rows) ((some head, []) :: envelopes)
        ((some head, steps) :: walkRows) result
        (sourceSeedProgramRecord I headers overlay proper head (incoming head) order flag :: records)
  | rejected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat} {pops : List V}
      {scans : List (V × List V × List V)} (flag : Bool) (flags : List Bool) (order : List V) :
      order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1 →
      I.vertices.any (repairSeeds I headers overlay proper head) = true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceCollectRun (repairCollection I headers overlay proper head) incoming
        (sourceRepairSeedBuild I headers overlay proper head (incoming head)) pops scans none →
      SourceSeedProgramDecoration I registered headers incoming representation (flag :: flags)
        (head :: rest) overlay proper
        [(some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1, pops, scans)]
        [(some head, repairStructuralBody I headers overlay proper head)] [(some head, steps)] none
        [sourceSeedProgramRecord I headers overlay proper head (incoming head) order flag]
  | collected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat} {pops body : List V}
      {scans : List (V × List V × List V)} {rows envelopes walkRows result records}
      (flag : Bool) {flags : List Bool} (order : List V)
      (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
      (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
      (walks : SourceSeedWalks I headers overlay proper head (incoming head) steps)
      (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming
        (sourceRepairSeedBuild I headers overlay proper head (incoming head)) pops scans (some body)) :
      SourceSeedProgramDecoration I registered headers incoming representation flags rest
        (writeBody overlay head body)
        (sourceRepairRun_preserves_proper I registered headers overlay proper head incoming representation
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))
          (sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation)
          run body rfl) rows envelopes walkRows result records →
      SourceSeedProgramDecoration I registered headers incoming representation (flag :: flags)
        (head :: rest) overlay proper
        ((some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1, pops, scans) :: rows)
        ((some head, repairStructuralBody I headers overlay proper head) :: envelopes)
        ((some head, steps) :: walkRows) result
        (sourceSeedProgramRecord I headers overlay proper head (incoming head) order flag :: records)

theorem sourceSeedProgramDecoration_physical (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceSeedProgramDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records) :
    SourceRepairPhysicalTraceRun I registered headers incoming representation candidates
      overlay proper rows envelopes walkRows result := by
  induction run with
  | done overlay proper => exact SourceRepairPhysicalTraceRun.done overlay proper
  | seedless _ _ _ empty walks _ ih => exact SourceRepairPhysicalTraceRun.seedless empty walks ih
  | rejected _ _ _ _ active walks collection => exact SourceRepairPhysicalTraceRun.rejected active walks collection
  | collected _ _ _ active walks collection _ ih => exact SourceRepairPhysicalTraceRun.collected active walks collection ih

theorem sourceSeedProgramDecoration_exists (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    (run : SourceRepairPhysicalTraceRun I registered headers incoming representation candidates
      overlay proper rows envelopes walkRows result) (flags : List Bool) (lengths : flags.length = candidates.length) :
    ∃ records, SourceSeedProgramDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records := by
  induction run generalizing flags with
  | done overlay proper =>
    have empty : flags = [] := by
      cases flags with
      | nil => rfl
      | cons flag flags => simp at lengths
    subst flags
    exact ⟨[], SourceSeedProgramDecoration.done overlay proper⟩
  | @seedless head rest overlay proper steps rows envelopes walkRows result empty walks tail ih =>
    cases flags with
    | nil => simp at lengths
    | cons flag flags =>
      have sizes : flags.length = rest.length := Nat.succ.inj lengths
      obtain ⟨records, decorated⟩ := ih flags sizes
      exact ⟨_, SourceSeedProgramDecoration.seedless flag _ (List.Perm.refl _) empty walks decorated⟩
  | @rejected head rest overlay proper steps pops scans active walks collection =>
    cases flags with
    | nil => simp at lengths
    | cons flag flags =>
      exact ⟨_, SourceSeedProgramDecoration.rejected flag flags _ (List.Perm.refl _) active walks collection⟩
  | @collected head rest overlay proper steps pops body scans rows envelopes walkRows result active walks collection tail ih =>
    cases flags with
    | nil => simp at lengths
    | cons flag flags =>
      have sizes : flags.length = rest.length := Nat.succ.inj lengths
      obtain ⟨records, decorated⟩ := ih flags sizes
      exact ⟨_, SourceSeedProgramDecoration.collected flag _ (List.Perm.refl _) active walks collection decorated⟩

theorem sourceSeedProgramDecoration_cost (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceSeedProgramDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records) :
    sourceSeedProgramTotal records ≤ 5 * rows.length + 14 * sourceRepairHeadWork I rows +
      2 * sourceRepairHeadWork I rows * jungleDepth I.jungle I.vertices := by
  induction run with
  | done => simp [sourceSeedProgramTotal, sourceRepairHeadWork, vertexWeightSum]
  | @seedless head rest overlay proper steps rows envelopes walkRows result records flag flags order enumeration empty walks tail ih =>
    have charge := sourceSeedProgramRecord_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    simp only [sourceSeedProgramTotal, sourceRepairHeadWork, vertexWeightSum_cons,
      List.length_cons, Nat.mul_add, Nat.add_mul] at *
    omega
  | @rejected head rest overlay proper steps pops scans flag flags order enumeration active walks collection =>
    have charge := sourceSeedProgramRecord_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    simpa only [sourceSeedProgramTotal, sourceRepairHeadWork, vertexWeightSum_cons,
      vertexWeightSum_nil, Nat.add_zero, List.length_cons, List.length_nil, Nat.mul_one] using charge
  | @collected head rest overlay proper steps pops body scans rows envelopes walkRows result records flag flags order enumeration active walks collection tail ih =>
    have charge := sourceSeedProgramRecord_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    simp only [sourceSeedProgramTotal, sourceRepairHeadWork, vertexWeightSum_cons,
      List.length_cons, Nat.mul_add, Nat.add_mul] at *
    omega

theorem sourceSeedProgram_seed_facts (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (flag : Bool) :
    let seeds := (sourceSeedProgram I headers overlay proper head (incoming head) order flag).1
    seeds.Nodup ∧ (∀ key, key ∈ seeds ↔ repairSeeds I headers overlay proper head key = true) ∧
      (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1 = seeds ∧
      (sourceSeedScan (repairCollection I headers overlay proper head)
        (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1.length = seeds.length := by
  dsimp only
  have same := sourceSeedProgram_permutation I registered headers overlay proper head incoming representation order enumeration flag
  have represented : ∀ key, key ∈ (sourceSeedProgram I headers overlay proper head (incoming head) order flag).1 ↔
      repairSeeds I headers overlay proper head key = true := by
    intro key
    rw [same.mem_iff]
    exact sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation key
  have fresh := same.nodup_iff.mpr (sourceRepairSeedBuild_nodup I headers overlay proper head (incoming head))
  have scanned := sourceSeedScan_success_scanned _ _
    (sourceRepairRun_seed_validation I headers overlay proper head _ represented)
  have oldScanned := sourceSeedScan_success_scanned _ _
    (sourceRepairRun_seed_validation I headers overlay proper head _
      (sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation))
  refine ⟨fresh, represented, scanned, ?_⟩
  rw [oldScanned]
  exact same.length_eq.symm

theorem sourceSeedProgram_seedless (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (flag : Bool) (empty : I.vertices.any (repairSeeds I headers overlay proper head) ≠ true) :
    (sourceSeedProgram I headers overlay proper head (incoming head) order flag).1 = [] := by
  have facts := sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag
  cases seeds : (sourceSeedProgram I headers overlay proper head (incoming head) order flag).1 with
  | nil => rfl
  | cons key rest =>
    have present : key ∈ (sourceSeedProgram I headers overlay proper head (incoming head) order flag).1 := by
      rw [seeds]
      exact List.mem_cons_self
    exact False.elim (empty (List.any_eq_true.mpr ⟨key, registered key, (facts.2.1 key).mp present⟩))

/-- These literal collector rows use the recorded two-pass seed sets.
The entire pop/scan/write chronology and the result are unchanged. -/
theorem sourceSeedProgramDecoration_literal (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceSeedProgramDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records) :
    ∃ literalRows, SourceRepairTraceRun I registered headers incoming representation candidates
        overlay proper literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceRepairSeedWork literalRows = sourceRepairSeedWork rows ∧
      sourceRepairBodyWork literalRows = sourceRepairBodyWork rows := by
  induction run with
  | done overlay proper => exact ⟨[], SourceRepairTraceRun.done overlay proper, rfl, rfl, rfl⟩
  | @seedless head rest overlay proper steps rows envelopes walkRows result records flag flags order enumeration empty walks tail ih =>
    obtain ⟨literalRows, source, seeds, seedWork, bodyWork⟩ := ih
    have noSeeds := sourceSeedProgram_seedless I registered headers overlay proper head incoming representation order enumeration flag empty
    refine ⟨(some head, [], [], []) :: literalRows, SourceRepairTraceRun.seedless empty source, ?_, ?_, ?_⟩
    · simpa only [List.map_cons, sourceSeedProgramRecord, noSeeds] using congrArg (List.cons []) seeds
    · simpa only [sourceRepairSeedWork, vertexWeightSum_cons, List.length_nil, Nat.zero_add] using seedWork
    · simpa only [sourceRepairBodyWork, vertexWeightSum_cons, List.length_nil,
        sourceScannedSlots, sourceEnqueueAttempts, vertexWeightSum_nil, Nat.zero_add] using bodyWork
  | @rejected head rest overlay proper steps pops scans flag flags order enumeration active walks collection =>
    let seeds := (sourceSeedProgram I headers overlay proper head (incoming head) order flag).1
    have facts := sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag
    have literal := sourceCollectRun_seed_permutation _ incoming
      (sourceSeedProgram_permutation I registered headers overlay proper head incoming representation order enumeration flag) collection
    refine ⟨[(some head, (sourceSeedScan _ seeds).1, pops, scans)],
      SourceRepairTraceRun.rejected active facts.1 facts.2.1 literal, ?_, ?_, rfl⟩
    · simp only [List.map_cons, List.map_nil, sourceSeedProgramRecord]
      exact congrArg (fun body => [body]) facts.2.2.1
    · simp only [sourceRepairSeedWork, vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero]
      rw [facts.2.2.1]
      exact facts.2.2.2.symm
  | @collected head rest overlay proper steps pops body scans rows envelopes walkRows result records flag flags order enumeration active walks collection tail ih =>
    obtain ⟨literalRows, source, recordedSeeds, seedWork, bodyWork⟩ := ih
    let seeds := (sourceSeedProgram I headers overlay proper head (incoming head) order flag).1
    have facts := sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag
    have literal := sourceCollectRun_seed_permutation _ incoming
      (sourceSeedProgram_permutation I registered headers overlay proper head incoming representation order enumeration flag) collection
    refine ⟨(some head, (sourceSeedScan _ seeds).1, pops, scans) :: literalRows,
      SourceRepairTraceRun.collected active facts.1 facts.2.1 literal source, ?_, ?_, ?_⟩
    · have validation : (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1 = seeds := facts.2.2.1
      change (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1 ::
          literalRows.map (fun row => row.2.1) = seeds :: records.map (fun record => record.seeds)
      rw [validation, recordedSeeds]
    · have validation : (sourceSeedScan (repairCollection I headers overlay proper head) seeds).1.length =
          (sourceSeedScan (repairCollection I headers overlay proper head)
            (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1.length :=
        (congrArg List.length facts.2.2.1).trans facts.2.2.2.symm
      simp only [sourceRepairSeedWork, vertexWeightSum_cons] at seedWork ⊢
      rw [validation, seedWork]
    · simp only [sourceRepairBodyWork, vertexWeightSum_cons] at bodyWork ⊢
      rw [bodyWork]

theorem sourceSeedProgramDecoration_rows_le_candidates (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceSeedProgramDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records) : rows.length ≤ candidates.length := by
  induction run with
  | done => exact Nat.le_refl 0
  | seedless _ _ _ _ _ _ ih => simpa only [List.length_cons] using Nat.succ_le_succ ih
  | rejected => simp
  | collected _ _ _ _ _ _ _ ih => simpa only [List.length_cons] using Nat.succ_le_succ ih

@[expose] def rehangSeedProgramFlags (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) : List Bool :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  List.replicate (recomputeCandidates current.jungle old.vertices moved affected).length true ++
    List.replicate (reattachmentCandidates current.jungle old.vertices moved).length false

theorem rehangSeedProgramFlags_length (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state) (moved : List V) :
    (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved).length =
      (repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved).length := by
  simp only [rehangSeedProgramFlags, repairCandidates, List.length_append, List.length_replicate]

@[expose] def SourceRehangSeedProgramRun (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (rows : List (Option V × List V × List V × List (V × List V × List V)))
    (envelopes : List (Option V × List V)) (walkRows : List (Option V × List Nat))
    (result : Option (Overlay V)) (records : List (SeedProgramRecord V)) : Prop :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  SourceSeedProgramDecoration current registered state.headers incoming representation
    (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved)
    candidates overlay proper rows envelopes walkRows result records

theorem sourceRehangSeedProgramRun_exists (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true) :
    ∃ rows envelopes walkRows result records, SourceRehangSeedProgramRun old current oldRegistered oldUnique
      registered state forest moved region parents incoming representation rows envelopes walkRows result records := by
  obtain ⟨rows, envelopes, walkRows, result, physical⟩ := sourceRehangPhysicalTraceRun_exists old current
    oldRegistered oldUnique registered state forest moved region parents incoming representation
  unfold SourceRehangPhysicalTraceRun at physical
  obtain ⟨records, decorated⟩ := sourceSeedProgramDecoration_exists current registered state.headers incoming
    representation physical (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved)
    (rehangSeedProgramFlags_length old current oldRegistered oldUnique state forest moved)
  exact ⟨rows, envelopes, walkRows, result, records, decorated⟩

theorem sourceRehangSeedProgramRun_literal (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceRehangSeedProgramRun old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation rows envelopes walkRows result records) :
    ∃ literalRows, SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceRepairSeedWork literalRows = sourceRepairSeedWork rows ∧
      sourceRepairBodyWork literalRows = sourceRepairBodyWork rows := by
  unfold SourceRehangSeedProgramRun at run
  exact sourceSeedProgramDecoration_literal current registered state.headers incoming representation run

theorem sourceRehangSeedProgramRun_work (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceRehangSeedProgramRun old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation rows envelopes walkRows result records) :
    sourceSeedProgramTotal records ≤ 10 * old.vertices.length + 28 * edgeCount current +
      4 * edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold SourceRehangSeedProgramRun at run
  have physical := sourceSeedProgramDecoration_physical current registered state.headers incoming representation run
  have source := sourceRepairPhysicalTraceRun_source current registered state.headers incoming representation physical
  have work := sourceSeedProgramDecoration_cost current registered state.headers incoming representation unique run
  have size := sourceSeedProgramDecoration_rows_le_candidates current registered state.headers incoming representation run
  have raw := repairCandidates_length_le_twice_vertices old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldRegistered oldUnique
  have heads := sourceRepairTraceRun_head_work current registered state.headers incoming representation source
  have same : envelopes = (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 :=
    (sourceRepairTraceRun_same_initial current registered state.headers incoming representation source).2
  rw [same] at heads
  have degree := rehangStructuralTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique
    registered state forest moved region parents
  have headBound : sourceRepairHeadWork current rows ≤ 2 * edgeCount current := by
    rw [heads]
    simpa only [degreeWork, vertexWeightSum] using degree
  have countBound : rows.length ≤ 2 * old.vertices.length := Nat.le_trans size raw
  have climbs := Nat.mul_le_mul_right (jungleDepth current.jungle current.vertices) (Nat.mul_le_mul_left 2 headBound)
  have coeff : 2 * (2 * edgeCount current) = 4 * edgeCount current := by omega
  rw [coeff] at climbs
  omega

/-- Literal seed-program API/helper events and the SAME collector's seed
validations, pops, partial scans and enqueue attempts. This count does not
assign constant machine time to hash operations or ancestor helper calls. -/
theorem insertion_sourceRehangSeedProgramRun_combined (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (incoming : V → List V)
    (representation : ∀ node src, src ∈ incoming node ↔ current.edge src node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceRehangSeedProgramRun old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes walkRows result records) :
    ∃ literalRows, SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceSeedProgramTotal records + sourceRepairSeedWork literalRows + sourceRepairBodyWork literalRows ≤
        10 * old.vertices.length + 30 * edgeCount current +
          7 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨literalRows, literal, seeds, _, _⟩ := sourceRehangSeedProgramRun_literal old current
    oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents incoming representation run
  have program := sourceRehangSeedProgramRun_work old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents incoming representation unique run
  have collector := insertion_sourceRehangTraceRun_work old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single incoming representation unique literal
  refine ⟨literalRows, literal, seeds, ?_⟩
  simp only [Nat.mul_assoc] at program ⊢
  omega

theorem deletion_sourceRehangSeedProgramRun_combined (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ a b, current.edge a b = true → old.edge a b = true)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceRehangSeedProgramRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes walkRows result records) :
    ∃ literalRows, SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceSeedProgramTotal records + sourceRepairSeedWork literalRows + sourceRepairBodyWork literalRows ≤
        10 * old.vertices.length + 30 * edgeCount current +
          7 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨literalRows, literal, seeds, _, _⟩ := sourceRehangSeedProgramRun_literal old current
    oldRegistered oldUnique registered state forest moved region parents incoming representation run
  have program := sourceRehangSeedProgramRun_work old current oldRegistered oldUnique registered
    state forest moved region parents incoming representation unique run
  have collector := deletion_sourceRehangTraceRun_work old current oldValid valid oldRegistered oldUnique
    registered state forest moved region parents inclusion incoming representation unique literal
  refine ⟨literalRows, literal, seeds, ?_⟩
  simp only [Nat.mul_assoc] at program ⊢
  omega

end LNF.Reducible
