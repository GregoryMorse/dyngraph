module

public import LNF.Reducible.SourceCollectPrimitiveRun
public import LNF.Reducible.SourceSeedPrimitiveTrace

public section

/-! The SAME first-rehang query chronology now carries literal seed,
collector, caller-guard and commit events. Actual conditional calls,
short circuits, body writes and final rejection are retained. These are
API/scalar/helper counts; physical Python hash/table runtime is separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceRepairEvent (V : Type u) where
  | seed : SourceSeedPrimitiveEvent V → SourceRepairEvent V
  | collect : SourceCollectEvent V → SourceRepairEvent V
  | seedLen : SourceRepairEvent V
  | comparison : SourceRepairEvent V

@[expose] def sourceRepairQueryEvents (seed : List (SourceSeedPrimitiveEvent V))
    (collect : List (SourceCollectEvent V)) (called : Bool) : List (SourceRepairEvent V) :=
  seed.map .seed ++ [.seedLen, .comparison] ++ collect.map .collect ++
    (if called then [.comparison] else [])

@[expose] def sourceRepairProgramTotal (rows : List (List (SourceRepairEvent V))) : Nat :=
  vertexWeightSum List.length rows

abbrev sourceRepairProgramSeedRepresentation (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (flag : Bool) : ∀ key,
      key ∈ (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1 ↔
        repairSeeds I headers overlay proper head key = true :=
  (sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag).2.1

theorem sourceRepairProgram_invoked (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay)
    (head : V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (order : List V)
    (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
    (flag : Bool) :
    (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1 ≠ [] ↔
      I.vertices.any (repairSeeds I headers overlay proper head) = true := by
  constructor
  · intro nonempty
    by_cases active : I.vertices.any (repairSeeds I headers overlay proper head) = true
    · exact active
    · exact False.elim (nonempty (sourceSeedProgram_seedless I registered headers overlay proper head incoming representation order enumeration flag active))
  · intro active empty
    obtain ⟨key, _, seeded⟩ := List.any_eq_true.mp active
    have present := (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation
      order enumeration flag key).mpr seeded
    rw [empty] at present
    exact List.not_mem_nil present

inductive SourceRepairProgramRun (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    List Bool → (candidates : List V) → (overlay : Overlay V) → ProperEffective I.jungle headers overlay →
      List (Option V × List V × List V × List (V × List V × List V)) →
      List (Option V × List V) → Option (Overlay V) → List (List (SourceRepairEvent V)) → Prop where
  | done (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
      SourceRepairProgramRun I registered headers incoming representation [] [] overlay proper [] [] (some overlay) []
  | seedless {head : V} {rest : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
      {steps : List Nat} {rows envelopes result events} (flag : Bool) {flags : List Bool} (order : List V) :
      order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1 →
      I.vertices.any (repairSeeds I headers overlay proper head) ≠ true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceRepairProgramRun I registered headers incoming representation flags rest overlay proper rows envelopes result events →
      SourceRepairProgramRun I registered headers incoming representation (flag :: flags) (head :: rest) overlay proper
        ((some head, [], [], []) :: rows) ((some head, []) :: envelopes) result
        (sourceRepairQueryEvents (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).2 [] false :: events)
  | rejected {head : V} {rest : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
      {steps : List Nat} {pops : List V} {scans : List (V × List V × List V)}
      {collect : List (SourceCollectEvent V)} (flag : Bool) (flags : List Bool) (order : List V)
      (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1) :
      I.vertices.any (repairSeeds I headers overlay proper head) = true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceCollectPrimitiveRun I headers overlay proper head incoming
        (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1
        (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag)
        pops scans none collect →
      SourceRepairProgramRun I registered headers incoming representation (flag :: flags) (head :: rest) overlay proper
        [(some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1).1, pops, scans)]
        [(some head, repairStructuralBody I headers overlay proper head)] none
        [sourceRepairQueryEvents (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).2 collect true]
  | collected {head : V} {rest : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
      {steps : List Nat} {pops body : List V} {scans : List (V × List V × List V)}
      {rows envelopes result events} {collect : List (SourceCollectEvent V)} (flag : Bool) {flags : List Bool} (order : List V)
      (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
      (active : I.vertices.any (repairSeeds I headers overlay proper head) = true)
      (walks : SourceSeedWalks I headers overlay proper head (incoming head) steps)
      (collection : SourceCollectPrimitiveRun I headers overlay proper head incoming
        (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1
        (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag)
        pops scans (some body) collect) :
      SourceRepairProgramRun I registered headers incoming representation flags rest (writeBody overlay head body)
        (sourceRepairRun_preserves_proper I registered headers overlay proper head incoming representation
          (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1
          (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag)
          (sourceCollectPrimitiveRun_source I registered headers overlay proper head incoming representation
            (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1
            (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag)
            collection) body rfl) rows envelopes result events →
      SourceRepairProgramRun I registered headers incoming representation (flag :: flags) (head :: rest) overlay proper
        ((some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).1).1, pops, scans) :: rows)
        ((some head, repairStructuralBody I headers overlay proper head) :: envelopes) result
        (sourceRepairQueryEvents (sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).2 collect true :: events)

theorem sourceRepairProgramRun_source (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result events) :
    SourceRepairTraceRun I registered headers incoming representation candidates overlay proper rows envelopes result := by
  induction run with
  | done overlay proper => exact SourceRepairTraceRun.done overlay proper
  | seedless flag order enumeration empty walks tail ih => exact SourceRepairTraceRun.seedless empty ih
  | @rejected head rest overlay proper steps pops scans collect flag flags order enumeration active walks collection =>
    have unique := (sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag).1
    exact SourceRepairTraceRun.rejected active unique
      (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag)
      (sourceCollectPrimitiveRun_source I registered headers overlay proper head incoming representation _ _ collection)
  | @collected head rest overlay proper steps pops body scans rows envelopes result events collect flag flags order enumeration active walks collection tail ih =>
    have unique := (sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag).1
    exact SourceRepairTraceRun.collected active unique
      (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag)
      (sourceCollectPrimitiveRun_source I registered headers overlay proper head incoming representation _ _ collection) ih

theorem sourceRepairProgramRun_exists (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)} {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceSeedPrimitiveDecoration I registered headers incoming representation flags candidates overlay proper
      rows envelopes walkRows result records primitives) :
    ∃ literalRows events, SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper
      literalRows envelopes result events := by
  induction run with
  | done overlay proper => exact ⟨[], [], SourceRepairProgramRun.done overlay proper⟩
  | seedless flag order enumeration empty walks tail ih =>
    obtain ⟨literalRows, events, literal⟩ := ih
    exact ⟨_, _, SourceRepairProgramRun.seedless flag order enumeration empty walks literal⟩
  | @rejected head rest overlay proper steps pops scans flag flags order enumeration active walks collection =>
    have literal := sourceCollectRun_seed_permutation _ incoming
      (sourceSeedPrimitiveProgram_permutation I registered headers overlay proper head incoming representation order enumeration flag) collection
    obtain ⟨events, refined⟩ := sourceCollectPrimitiveRun_exists I registered headers overlay proper head incoming representation _
      (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag) literal
    exact ⟨_, _, SourceRepairProgramRun.rejected flag flags order enumeration active walks refined⟩
  | @collected head rest overlay proper steps pops body scans rows envelopes walkRows result records primitives flag flags order enumeration active walks collection tail ih =>
    obtain ⟨literalRows, events, continued⟩ := ih
    have literal := sourceCollectRun_seed_permutation _ incoming
      (sourceSeedPrimitiveProgram_permutation I registered headers overlay proper head incoming representation order enumeration flag) collection
    obtain ⟨collect, refined⟩ := sourceCollectPrimitiveRun_exists I registered headers overlay proper head incoming representation _
      (sourceRepairProgramSeedRepresentation I registered headers overlay proper head incoming representation order enumeration flag) literal
    exact ⟨_, _, SourceRepairProgramRun.collected flag order enumeration active walks refined continued⟩

theorem sourceRepairProgramRun_rows (I : CollapseInputs V) (registered : ∀ key, key ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result events) :
    events.length = rows.length ∧ rows.length ≤ candidates.length := by
  induction run with
  | done => exact ⟨rfl, Nat.le_refl 0⟩
  | seedless _ _ _ _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, Nat.succ_le_succ ih.2⟩
  | rejected => simp
  | collected _ _ _ _ _ _ _ ih => exact ⟨congrArg Nat.succ ih.1, Nat.succ_le_succ ih.2⟩

theorem sourceRepairProgramRun_work (I : CollapseInputs V) (valid : ValidInput I)
    (registered : ∀ key, key ∈ I.vertices) (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result events) :
    sourceRepairProgramTotal events ≤ 18 * rows.length + 60 * sourceRepairHeadWork I rows +
      50 * sourceRepairHeadWork I rows * jungleDepth I.jungle I.vertices +
      (52 + 25 * jungleDepth I.jungle I.vertices) * closureRecordWork (inDegree I) envelopes := by
  induction run with
  | done => simp [sourceRepairProgramTotal, sourceRepairHeadWork, closureRecordWork, vertexWeightSum]
  | @seedless head rest overlay proper steps rows envelopes result events flag flags order enumeration empty walks tail ih =>
    have seed := sourceSeedPrimitiveProgram_degree_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    simp only [sourceRepairProgramTotal, sourceRepairQueryEvents, List.length_append, List.length_map,
      Bool.false_eq_true, ite_false, List.length_cons, List.length_nil, sourceRepairHeadWork, closureRecordWork,
      vertexWeightSum_cons, vertexWeightSum_nil, Nat.zero_add, Nat.add_zero, Nat.mul_add, Nat.add_mul] at *
    omega
  | @rejected head rest overlay proper steps pops scans collect flag flags order enumeration active walks collection =>
    have seed := sourceSeedPrimitiveProgram_degree_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    have seedUnique := (sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag).1
    have collector := sourceCollectPrimitiveRun_envelope_work I valid registered headers overlay proper head incoming
      representation unique _ seedUnique _ collection
    simp only [sourceRepairProgramTotal, sourceRepairQueryEvents, List.length_append, List.length_map,
      ite_true, List.length_cons, List.length_nil, sourceRepairHeadWork, closureRecordWork,
      vertexWeightSum_cons, vertexWeightSum_nil, Nat.add_zero, Nat.add_mul] at *
    omega
  | @collected head rest overlay proper steps pops body scans rows envelopes result events collect flag flags order enumeration active walks collection tail ih =>
    have seed := sourceSeedPrimitiveProgram_degree_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    have seedUnique := (sourceSeedProgram_seed_facts I registered headers overlay proper head incoming representation order enumeration flag).1
    have collector := sourceCollectPrimitiveRun_envelope_work I valid registered headers overlay proper head incoming
      representation unique _ seedUnique _ collection
    simp only [sourceRepairProgramTotal, sourceRepairQueryEvents, List.length_append, List.length_map,
      ite_true, List.length_cons, List.length_nil, sourceRepairHeadWork, closureRecordWork,
      vertexWeightSum_cons, Nat.mul_add, Nat.add_mul] at *
    omega

@[expose] def SourceRehangRepairProgramRun (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (rows : List (Option V × List V × List V × List (V × List V × List V)))
    (envelopes : List (Option V × List V))
    (result : Option (Overlay V)) (events : List (List (SourceRepairEvent V))) : Prop :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  SourceRepairProgramRun current registered state.headers incoming representation
    (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved)
    candidates overlay proper rows envelopes result events

theorem sourceRehangRepairProgramRun_exists (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true) :
    ∃ rows envelopes result events, SourceRehangRepairProgramRun old current oldRegistered oldUnique registered
      state forest moved region parents incoming representation rows envelopes result events := by
  obtain ⟨rows, envelopes, walkRows, result, records, primitives, run⟩ := sourceRehangSeedPrimitiveRun_exists
    old current oldRegistered oldUnique registered state forest moved region parents incoming representation
  unfold SourceRehangSeedPrimitiveRun at run
  obtain ⟨literalRows, events, literal⟩ := sourceRepairProgramRun_exists current registered state.headers incoming representation run
  exact ⟨literalRows, envelopes, result, events, literal⟩

theorem sourceRehangRepairProgramRun_source (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRehangRepairProgramRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result events) :
    SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result := by
  unfold SourceRehangRepairProgramRun at run
  exact sourceRepairProgramRun_source current registered state.headers incoming representation run

theorem sourceRehangRepairProgramRun_work (old current : CollapseInputs V) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRehangRepairProgramRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result events) :
    sourceRepairProgramTotal events ≤ 36 * old.vertices.length + 120 * edgeCount current +
      100 * edgeCount current * jungleDepth current.jungle current.vertices +
      (52 + 25 * jungleDepth current.jungle current.vertices) *
        closureRecordWork (inDegree current)
          (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 := by
  unfold SourceRehangRepairProgramRun at run
  have source := sourceRepairProgramRun_source current registered state.headers incoming representation run
  have work := sourceRepairProgramRun_work current valid registered state.headers incoming representation unique run
  have size := (sourceRepairProgramRun_rows current registered state.headers incoming representation run).2
  have raw := repairCandidates_length_le_twice_vertices old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldRegistered oldUnique
  have heads := sourceRepairTraceRun_head_work current registered state.headers incoming representation source
  have same : envelopes = (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 :=
    (sourceRepairTraceRun_same_initial current registered state.headers incoming representation source).2
  rw [same] at heads work
  have degree := rehangStructuralTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique
    registered state forest moved region parents
  have headBound : sourceRepairHeadWork current rows ≤ 2 * edgeCount current := by
    rw [heads]
    simpa only [degreeWork, vertexWeightSum] using degree
  have countBound : rows.length ≤ 2 * old.vertices.length := Nat.le_trans size raw
  have climbs := Nat.mul_le_mul_right (jungleDepth current.jungle current.vertices) (Nat.mul_le_mul_left 50 headBound)
  have coeff : 50 * (2 * edgeCount current) = 100 * edgeCount current := by omega
  rw [coeff] at climbs
  omega

theorem insertion_sourceRehangRepairProgramRun_work (old current : CollapseInputs V)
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
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRehangRepairProgramRun old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes result events) :
    sourceRepairProgramTotal events ≤ 36 * old.vertices.length + 120 * edgeCount current +
      152 * edgeCount current * jungleDepth current.jungle current.vertices +
      25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
  have program := sourceRehangRepairProgramRun_work old current valid oldRegistered oldUnique registered state forest
    moved (Or.inr ⟨target, subtree⟩) parents incoming representation unique run
  have body := insertion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single
  have scaled := Nat.mul_le_mul_left (52 + 25 * jungleDepth current.jungle current.vertices) body
  have reorder : 25 * jungleDepth current.jungle current.vertices *
      (edgeCount current * jungleDepth current.jungle current.vertices) =
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm (jungleDepth current.jungle current.vertices) (edgeCount current)]
  simp only [Nat.add_mul, reorder] at scaled
  simp only [Nat.add_mul, Nat.mul_assoc] at program scaled ⊢
  omega

theorem insertion_sourceRehangRepairProgramRun_exists_bounded (old current : CollapseInputs V)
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
 : ∃ rows envelopes result events,
      SourceRehangRepairProgramRun old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes result events ∧
      SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes result ∧
      sourceRepairProgramTotal events ≤ 36 * old.vertices.length + 120 * edgeCount current +
        152 * edgeCount current * jungleDepth current.jungle current.vertices +
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
  obtain ⟨rows, envelopes, result, events, literal⟩ := sourceRehangRepairProgramRun_exists old current oldRegistered oldUnique
    registered state forest moved (Or.inr ⟨target, subtree⟩) parents incoming representation
  have reference := sourceRehangRepairProgramRun_source old current oldRegistered oldUnique registered state forest
    moved (Or.inr ⟨target, subtree⟩) parents incoming representation literal
  have bound := insertion_sourceRehangRepairProgramRun_work old current oldValid valid oldRegistered oldUnique registered state forest moved
    source target adopted subtree parents single incoming representation unique literal
  exact ⟨rows, envelopes, result, events, literal, reference, bound⟩

theorem deletion_sourceRehangRepairProgramRun_work (old current : CollapseInputs V)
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
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)} {events : List (List (SourceRepairEvent V))}
    (run : SourceRehangRepairProgramRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result events) :
    sourceRepairProgramTotal events ≤ 36 * old.vertices.length + 120 * edgeCount current +
      152 * edgeCount current * jungleDepth current.jungle current.vertices +
      25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
  have program := sourceRehangRepairProgramRun_work old current valid oldRegistered oldUnique registered state forest
    moved region parents incoming representation unique run
  have body := deletion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered oldUnique
    registered state forest moved region parents inclusion
  have scaled := Nat.mul_le_mul_left (52 + 25 * jungleDepth current.jungle current.vertices) body
  have reorder : 25 * jungleDepth current.jungle current.vertices *
      (edgeCount current * jungleDepth current.jungle current.vertices) =
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm (jungleDepth current.jungle current.vertices) (edgeCount current)]
  simp only [Nat.add_mul, reorder] at scaled
  simp only [Nat.add_mul, Nat.mul_assoc] at program scaled ⊢
  omega

theorem deletion_sourceRehangRepairProgramRun_exists_bounded (old current : CollapseInputs V)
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
 : ∃ rows envelopes result events,
      SourceRehangRepairProgramRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation rows envelopes result events ∧
      SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation rows envelopes result ∧
      sourceRepairProgramTotal events ≤ 36 * old.vertices.length + 120 * edgeCount current +
        152 * edgeCount current * jungleDepth current.jungle current.vertices +
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
  obtain ⟨rows, envelopes, result, events, literal⟩ := sourceRehangRepairProgramRun_exists old current oldRegistered oldUnique
    registered state forest moved region parents incoming representation
  have reference := sourceRehangRepairProgramRun_source old current oldRegistered oldUnique registered state forest
    moved region parents incoming representation literal
  have bound := deletion_sourceRehangRepairProgramRun_work old current oldValid valid oldRegistered oldUnique registered state forest moved
    region parents inclusion incoming representation unique literal
  exact ⟨rows, envelopes, result, events, literal, reference, bound⟩

end LNF.Reducible
