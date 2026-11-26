module

public import LNF.Reducible.SourceSeedPrimitive
public import LNF.Reducible.SourceRehangTrace
public import LNF.Reducible.SourceSeedProgramTrace

public section

/-! Primitive helper events are generated at EVERY actual before-overlay
of the SAME chronological seed-program and collector run. Repeated
seedless queries and the final rejected partial collector are retained.
No supplied total, accepted output or desired cost certificate is used. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

def sourceSeedPrimitiveTotal (rows : List (List (SourceSeedPrimitiveEvent V))) : Nat :=
  vertexWeightSum List.length rows

inductive SourceSeedPrimitiveDecoration (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true) :
    List Bool → (candidates : List V) → (overlay : Overlay V) → ProperEffective I.jungle headers overlay →
      List (Option V × List V × List V × List (V × List V × List V)) →
      List (Option V × List V) → List (Option V × List Nat) → Option (Overlay V) →
      List (SeedProgramRecord V) → List (List (SourceSeedPrimitiveEvent V)) → Prop where
  | done (overlay : Overlay V) (proper : ProperEffective I.jungle headers overlay) :
      SourceSeedPrimitiveDecoration I registered headers incoming representation [] [] overlay proper
        [] [] [] (some overlay) [] []
  | seedless {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat}
      {rows envelopes walkRows result records primitives} (flag : Bool) {flags : List Bool} (order : List V) :
      order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1 →
      I.vertices.any (repairSeeds I headers overlay proper head) ≠ true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceSeedPrimitiveDecoration I registered headers incoming representation flags rest overlay proper
        rows envelopes walkRows result records primitives →
      SourceSeedPrimitiveDecoration I registered headers incoming representation (flag :: flags)
        (head :: rest) overlay proper ((some head, [], [], []) :: rows) ((some head, []) :: envelopes)
        ((some head, steps) :: walkRows) result
        (sourceSeedProgramRecord I headers overlay proper head (incoming head) order flag :: records)
        ((sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).2 :: primitives)
  | rejected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat} {pops : List V}
      {scans : List (V × List V × List V)} (flag : Bool) (flags : List Bool) (order : List V) :
      order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1 →
      I.vertices.any (repairSeeds I headers overlay proper head) = true →
      SourceSeedWalks I headers overlay proper head (incoming head) steps →
      SourceCollectRun (repairCollection I headers overlay proper head) incoming
        (sourceRepairSeedBuild I headers overlay proper head (incoming head)) pops scans none →
      SourceSeedPrimitiveDecoration I registered headers incoming representation (flag :: flags)
        (head :: rest) overlay proper
        [(some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1, pops, scans)]
        [(some head, repairStructuralBody I headers overlay proper head)] [(some head, steps)] none
        [sourceSeedProgramRecord I headers overlay proper head (incoming head) order flag]
        [(sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).2]
  | collected {head : V} {rest : List V} {overlay : Overlay V}
      {proper : ProperEffective I.jungle headers overlay} {steps : List Nat} {pops body : List V}
      {scans : List (V × List V × List V)} {rows envelopes walkRows result records primitives}
      (flag : Bool) {flags : List Bool} (order : List V)
      (enumeration : order.Perm (sourceSeedFirstPass I headers overlay proper head (incoming head) []).1)
      (seeded : I.vertices.any (repairSeeds I headers overlay proper head) = true)
      (walks : SourceSeedWalks I headers overlay proper head (incoming head) steps)
      (run : SourceCollectRun (repairCollection I headers overlay proper head) incoming
        (sourceRepairSeedBuild I headers overlay proper head (incoming head)) pops scans (some body)) :
      SourceSeedPrimitiveDecoration I registered headers incoming representation flags rest
        (writeBody overlay head body)
        (sourceRepairRun_preserves_proper I registered headers overlay proper head incoming representation
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))
          (sourceRepairSeedBuild_represents I registered headers overlay proper head incoming representation)
          run body rfl) rows envelopes walkRows result records primitives →
      SourceSeedPrimitiveDecoration I registered headers incoming representation (flag :: flags)
        (head :: rest) overlay proper
        ((some head, (sourceSeedScan (repairCollection I headers overlay proper head)
          (sourceRepairSeedBuild I headers overlay proper head (incoming head))).1, pops, scans) :: rows)
        ((some head, repairStructuralBody I headers overlay proper head) :: envelopes)
        ((some head, steps) :: walkRows) result
        (sourceSeedProgramRecord I headers overlay proper head (incoming head) order flag :: records)
        ((sourceSeedPrimitiveProgram I headers overlay proper head (incoming head) order flag).2 :: primitives)

theorem sourceSeedPrimitiveDecoration_source (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceSeedPrimitiveDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records primitives) :
    SourceSeedProgramDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records := by
  induction run with
  | done overlay proper => exact SourceSeedProgramDecoration.done overlay proper
  | seedless flag order enumeration empty walks tail ih =>
    exact SourceSeedProgramDecoration.seedless flag order enumeration empty walks ih
  | rejected flag flags order enumeration active walks collection =>
    exact SourceSeedProgramDecoration.rejected flag flags order enumeration active walks collection
  | collected flag order enumeration active walks collection tail ih =>
    exact SourceSeedProgramDecoration.collected flag order enumeration active walks collection ih

theorem sourceSeedPrimitiveDecoration_exists (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    (run : SourceSeedProgramDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records) :
    ∃ primitives, SourceSeedPrimitiveDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records primitives := by
  induction run with
  | done overlay proper => exact ⟨[], SourceSeedPrimitiveDecoration.done overlay proper⟩
  | seedless flag order enumeration empty walks tail ih =>
    obtain ⟨primitives, decorated⟩ := ih
    exact ⟨_, SourceSeedPrimitiveDecoration.seedless flag order enumeration empty walks decorated⟩
  | rejected flag flags order enumeration active walks collection =>
    exact ⟨_, SourceSeedPrimitiveDecoration.rejected flag flags order enumeration active walks collection⟩
  | collected flag order enumeration active walks collection tail ih =>
    obtain ⟨primitives, decorated⟩ := ih
    exact ⟨_, SourceSeedPrimitiveDecoration.collected flag order enumeration active walks collection decorated⟩

theorem sourceSeedPrimitiveDecoration_rows (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceSeedPrimitiveDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records primitives) :
    primitives.length = rows.length ∧ primitives.length = records.length := by
  induction run with
  | done => exact ⟨rfl, rfl⟩
  | seedless _ _ _ _ _ _ ih => simpa only [List.length_cons] using ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩
  | rejected => exact ⟨rfl, rfl⟩
  | collected _ _ _ _ _ _ _ ih => simpa only [List.length_cons] using ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem sourceSeedPrimitiveDecoration_cost (I : CollapseInputs V)
    (registered : ∀ node, node ∈ I.vertices) (headers : V → Option V)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    (unique : ∀ node, (incoming node).Nodup)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {walkRows : List (Option V × List Nat)} {result : Option (Overlay V)}
    {records : List (SeedProgramRecord V)}
    {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceSeedPrimitiveDecoration I registered headers incoming representation flags candidates
      overlay proper rows envelopes walkRows result records primitives) :
    sourceSeedPrimitiveTotal primitives ≤ 5 * rows.length + 44 * sourceRepairHeadWork I rows +
      50 * sourceRepairHeadWork I rows * jungleDepth I.jungle I.vertices := by
  induction run with
  | done => simp [sourceSeedPrimitiveTotal, sourceRepairHeadWork, vertexWeightSum]
  | @seedless head rest overlay proper steps rows envelopes walkRows result records primitives flag flags order enumeration empty walks tail ih =>
    have charge := sourceSeedPrimitiveProgram_degree_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    simp only [sourceSeedPrimitiveTotal, sourceRepairHeadWork, vertexWeightSum_cons,
      List.length_cons, Nat.mul_add, Nat.add_mul] at *
    omega
  | @rejected head rest overlay proper steps pops scans flag flags order enumeration active walks collection =>
    have charge := sourceSeedPrimitiveProgram_degree_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    simpa only [sourceSeedPrimitiveTotal, sourceRepairHeadWork, vertexWeightSum_cons,
      vertexWeightSum_nil, Nat.add_zero, List.length_cons, List.length_nil, Nat.mul_one] using charge
  | @collected head rest overlay proper steps pops body scans rows envelopes walkRows result records primitives flag flags order enumeration active walks collection tail ih =>
    have charge := sourceSeedPrimitiveProgram_degree_work I registered headers overlay proper head incoming representation
      (unique head) order enumeration flag walks
    simp only [sourceSeedPrimitiveTotal, sourceRepairHeadWork, vertexWeightSum_cons,
      List.length_cons, Nat.mul_add, Nat.add_mul] at *
    omega

@[expose] def SourceRehangSeedPrimitiveRun (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (rows : List (Option V × List V × List V × List (V × List V × List V)))
    (envelopes : List (Option V × List V)) (walkRows : List (Option V × List Nat))
    (result : Option (Overlay V)) (records : List (SeedProgramRecord V))
    (primitives : List (List (SourceSeedPrimitiveEvent V))) : Prop :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  SourceSeedPrimitiveDecoration current registered state.headers incoming representation
    (rehangSeedProgramFlags old current oldRegistered oldUnique state forest moved)
    candidates overlay proper rows envelopes walkRows result records primitives

theorem sourceRehangSeedPrimitiveRun_exists (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true) :
    ∃ rows envelopes walkRows result records primitives, SourceRehangSeedPrimitiveRun old current oldRegistered oldUnique
      registered state forest moved region parents incoming representation rows envelopes walkRows result records primitives := by
  obtain ⟨rows, envelopes, walkRows, result, records, source⟩ := sourceRehangSeedProgramRun_exists old current
    oldRegistered oldUnique registered state forest moved region parents incoming representation
  unfold SourceRehangSeedProgramRun at source
  obtain ⟨primitives, expanded⟩ := sourceSeedPrimitiveDecoration_exists current registered state.headers incoming
    representation source
  exact ⟨rows, envelopes, walkRows, result, records, primitives, expanded⟩

theorem sourceRehangSeedPrimitiveRun_literal (old current : CollapseInputs V)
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
    {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceRehangSeedPrimitiveRun old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation rows envelopes walkRows result records primitives) :
    ∃ literalRows, SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceRepairSeedWork literalRows = sourceRepairSeedWork rows ∧
      sourceRepairBodyWork literalRows = sourceRepairBodyWork rows := by
  unfold SourceRehangSeedPrimitiveRun at run
  exact sourceSeedProgramDecoration_literal current registered state.headers incoming representation
    (sourceSeedPrimitiveDecoration_source current registered state.headers incoming representation run)

theorem sourceRehangSeedPrimitiveRun_work (old current : CollapseInputs V)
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
    {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceRehangSeedPrimitiveRun old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation rows envelopes walkRows result records primitives) :
    sourceSeedPrimitiveTotal primitives ≤ 10 * old.vertices.length + 88 * edgeCount current +
      100 * edgeCount current * jungleDepth current.jungle current.vertices := by
  unfold SourceRehangSeedPrimitiveRun at run
  have decorated := sourceSeedPrimitiveDecoration_source current registered state.headers incoming representation run
  have physical := sourceSeedProgramDecoration_physical current registered state.headers incoming representation decorated
  have source := sourceRepairPhysicalTraceRun_source current registered state.headers incoming representation physical
  have work := sourceSeedPrimitiveDecoration_cost current registered state.headers incoming representation unique run
  have size := sourceSeedProgramDecoration_rows_le_candidates current registered state.headers incoming representation decorated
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
  have climbs := Nat.mul_le_mul_right (jungleDepth current.jungle current.vertices) (Nat.mul_le_mul_left 50 headBound)
  have coeff : 50 * (2 * edgeCount current) = 100 * edgeCount current := by omega
  rw [coeff] at climbs
  omega

/-- Literal seed-program API/helper events and the SAME collector's seed
validations, pops, partial scans and enqueue attempts. This count does not
assign constant machine time to hash operations or ancestor helper calls. -/
theorem insertion_sourceRehangSeedPrimitiveRun_combined (old current : CollapseInputs V)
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
    {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceRehangSeedPrimitiveRun old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes walkRows result records primitives) :
    ∃ literalRows, SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceSeedPrimitiveTotal primitives + sourceRepairSeedWork literalRows + sourceRepairBodyWork literalRows ≤
        10 * old.vertices.length + 90 * edgeCount current +
          103 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨literalRows, literal, seeds, _, _⟩ := sourceRehangSeedPrimitiveRun_literal old current
    oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents incoming representation run
  have program := sourceRehangSeedPrimitiveRun_work old current oldRegistered oldUnique registered
    state forest moved (Or.inr ⟨target, subtree⟩) parents incoming representation unique run
  have collector := insertion_sourceRehangTraceRun_work old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single incoming representation unique literal
  refine ⟨literalRows, literal, seeds, ?_⟩
  simp only [Nat.mul_assoc] at program ⊢
  omega

theorem deletion_sourceRehangSeedPrimitiveRun_combined (old current : CollapseInputs V)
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
    {primitives : List (List (SourceSeedPrimitiveEvent V))}
    (run : SourceRehangSeedPrimitiveRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes walkRows result records primitives) :
    ∃ literalRows, SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceSeedPrimitiveTotal primitives + sourceRepairSeedWork literalRows + sourceRepairBodyWork literalRows ≤
        10 * old.vertices.length + 90 * edgeCount current +
          103 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨literalRows, literal, seeds, _, _⟩ := sourceRehangSeedPrimitiveRun_literal old current
    oldRegistered oldUnique registered state forest moved region parents incoming representation run
  have program := sourceRehangSeedPrimitiveRun_work old current oldRegistered oldUnique registered
    state forest moved region parents incoming representation unique run
  have collector := deletion_sourceRehangTraceRun_work old current oldValid valid oldRegistered oldUnique
    registered state forest moved region parents inclusion incoming representation unique literal
  refine ⟨literalRows, literal, seeds, ?_⟩
  simp only [Nat.mul_assoc] at program ⊢
  omega

theorem insertion_sourceRehangSeedPrimitiveRun_exists_bounded (old current : CollapseInputs V)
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
    : ∃ rows envelopes walkRows result records primitives literalRows,
      SourceRehangSeedPrimitiveRun old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes walkRows result records primitives ∧
      SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceSeedPrimitiveTotal primitives + sourceRepairSeedWork literalRows + sourceRepairBodyWork literalRows ≤
        10 * old.vertices.length + 90 * edgeCount current +
          103 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨rows, envelopes, walkRows, result, records, primitives, run⟩ := sourceRehangSeedPrimitiveRun_exists
    old current oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents incoming representation
  obtain ⟨literalRows, literal, seeds, bound⟩ := insertion_sourceRehangSeedPrimitiveRun_combined old current oldValid valid oldRegistered oldUnique
    registered state forest moved source target adopted subtree parents single incoming representation unique run
  exact ⟨rows, envelopes, walkRows, result, records, primitives, literalRows, run, literal, seeds, bound⟩

theorem deletion_sourceRehangSeedPrimitiveRun_exists_bounded (old current : CollapseInputs V)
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
    : ∃ rows envelopes walkRows result records primitives literalRows,
      SourceRehangSeedPrimitiveRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation rows envelopes walkRows result records primitives ∧
      SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation literalRows envelopes result ∧
      literalRows.map (fun row => row.2.1) = records.map (fun record => record.seeds) ∧
      sourceSeedPrimitiveTotal primitives + sourceRepairSeedWork literalRows + sourceRepairBodyWork literalRows ≤
        10 * old.vertices.length + 90 * edgeCount current +
          103 * edgeCount current * jungleDepth current.jungle current.vertices := by
  obtain ⟨rows, envelopes, walkRows, result, records, primitives, run⟩ := sourceRehangSeedPrimitiveRun_exists
    old current oldRegistered oldUnique registered state forest moved region parents incoming representation
  obtain ⟨literalRows, literal, seeds, bound⟩ := deletion_sourceRehangSeedPrimitiveRun_combined old current oldValid valid oldRegistered oldUnique
    registered state forest moved region parents inclusion incoming representation unique run
  exact ⟨rows, envelopes, walkRows, result, records, primitives, literalRows, run, literal, seeds, bound⟩

end LNF.Reducible
