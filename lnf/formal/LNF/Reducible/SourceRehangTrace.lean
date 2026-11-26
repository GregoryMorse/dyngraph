module

public import LNF.Reducible.SourceRepairTraceWork
public import LNF.Reducible.StructuralQueryWork

public section

/-! The source collector is started from the actual first-rehang preparation:
old strict headers, computed affected vertices, raw candidates, and the
clearing overlay. Its rows include seedless and rejected occurrences. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def SourceRehangTraceRun (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (rows : List (Option V × List V × List V × List (V × List V × List V)))
    (envelopes : List (Option V × List V)) (result : Option (Overlay V)) : Prop :=
  let strict := maintained_strict_headers old oldRegistered oldUnique state forest
  let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
  let candidates := repairCandidates old.jungle current.jungle state.headers strict state.types old.vertices moved
  let overlay := clearingOverlay old.jungle current.jungle state.headers strict old.vertices moved affected
  let proper := clearing_proper old.jungle current.jungle state.headers strict
    (forest_exact_dominance_nested old oldRegistered oldUnique state forest).ancestry
    old.vertices moved affected oldRegistered region parents
  SourceRepairTraceRun current registered state.headers incoming representation
    candidates overlay proper rows envelopes result

theorem sourceRehangTraceRun_exists (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (currentUnique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true) :
    ∃ rows envelopes result, SourceRehangTraceRun old current oldRegistered oldUnique registered
      state forest moved region parents incoming representation rows envelopes result := by
  unfold SourceRehangTraceRun
  exact sourceRepairTraceRun_exists current registered currentUnique state.headers incoming representation _ _ _

theorem sourceRehangTraceRun_reference (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result) :
    SourceOutcomeEquivalent result
      (rehangStages old current oldRegistered oldUnique registered state forest moved region parents) ∧
    envelopes = (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 := by
  unfold SourceRehangTraceRun at run
  exact sourceRepairTraceRun_same_initial current registered state.headers incoming representation run

theorem sourceRehangTraceRun_candidate_prefix (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result) :
    ∃ remaining, rows.filterMap (fun row => row.1) ++ remaining =
      repairCandidates old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved := by
  unfold SourceRehangTraceRun at run
  exact sourceRepairTraceRun_candidate_prefix current registered state.headers incoming representation run

theorem sourceRehangTraceRun_work (old current : CollapseInputs V)
    (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (incomingUnique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result)
    (bodyBound : closureRecordWork (inDegree current)
      (rehangStructuralTrace old current oldRegistered oldUnique registered state forest moved region parents).1 ≤
        edgeCount current * jungleDepth current.jungle current.vertices) :
    sourceRepairSeedWork rows + sourceRepairBodyWork rows ≤
      2 * edgeCount current + 3 * (edgeCount current * jungleDepth current.jungle current.vertices) := by
  unfold SourceRehangTraceRun at run
  have work := sourceRepairTraceRun_reference_work current valid registered state.headers incoming
    representation incomingUnique run
  have charged : sourceRepairSeedWork rows + sourceRepairBodyWork rows ≤
      vertexWeightSum (inDegree current)
        (realRecordHeads (rehangStructuralTrace old current oldRegistered oldUnique registered
          state forest moved region parents).1) +
      3 * closureRecordWork (inDegree current)
        (rehangStructuralTrace old current oldRegistered oldUnique registered
          state forest moved region parents).1 := by
    simpa only [rehangStructuralTrace] using work
  have seed := rehangStructuralTrace_seed_degree_le_twice_edges old current oldRegistered oldUnique
    registered state forest moved region parents
  have seedCharge : vertexWeightSum (inDegree current)
      (realRecordHeads (rehangStructuralTrace old current oldRegistered oldUnique registered
        state forest moved region parents).1) ≤ 2 * edgeCount current := by
    simpa only [degreeWork, vertexWeightSum] using seed
  omega

theorem insertion_sourceRehangTraceRun_work (old current : CollapseInputs V)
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
    (incomingUnique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes result) :
    sourceRepairSeedWork rows + sourceRepairBodyWork rows ≤
      2 * edgeCount current + 3 * (edgeCount current * jungleDepth current.jungle current.vertices) :=
  sourceRehangTraceRun_work old current valid oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents incoming representation incomingUnique run
    (insertion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered
      oldUnique registered state forest moved source target adopted subtree parents single)

theorem deletion_sourceRehangTraceRun_work (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (incoming : V → List V)
    (representation : ∀ node src, src ∈ incoming node ↔ current.edge src node = true)
    (incomingUnique : ∀ node, (incoming node).Nodup)
    {rows : List (Option V × List V × List V × List (V × List V × List V))}
    {envelopes : List (Option V × List V)} {result : Option (Overlay V)}
    (run : SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
      region parents incoming representation rows envelopes result) :
    sourceRepairSeedWork rows + sourceRepairBodyWork rows ≤
      2 * edgeCount current + 3 * (edgeCount current * jungleDepth current.jungle current.vertices) :=
  sourceRehangTraceRun_work old current valid oldRegistered oldUnique registered state forest moved
    region parents incoming representation incomingUnique run
    (deletion_rehangStructuralTrace_body_degree_le_depth_edges old current oldValid valid oldRegistered
      oldUnique registered state forest moved region parents inclusion)

/-- For a TREE insertion the complete source execution exists, with its
actual chronological prefix and bounded work, for either final outcome. -/
theorem insertion_sourceRehangTrace_exists_bounded (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (currentUnique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (incoming : V → List V)
    (representation : ∀ node src, src ∈ incoming node ↔ current.edge src node = true)
    (incomingUnique : ∀ node, (incoming node).Nodup) :
    ∃ rows envelopes result,
      SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes result ∧
      SourceOutcomeEquivalent result
        (rehangStages old current oldRegistered oldUnique registered state forest moved
          (Or.inr ⟨target, subtree⟩) parents) ∧
      (∃ remaining, rows.filterMap (fun row => row.1) ++ remaining =
        repairCandidates old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) ∧
      sourceRepairSeedWork rows + sourceRepairBodyWork rows ≤
        2 * edgeCount current + 3 * (edgeCount current * jungleDepth current.jungle current.vertices) := by
  obtain ⟨rows, envelopes, result, run⟩ := sourceRehangTraceRun_exists old current oldRegistered
    oldUnique registered currentUnique state forest moved (Or.inr ⟨target, subtree⟩) parents
    incoming representation
  exact ⟨rows, envelopes, result, run,
    (sourceRehangTraceRun_reference old current oldRegistered oldUnique registered state forest
      moved (Or.inr ⟨target, subtree⟩) parents incoming representation run).1,
    sourceRehangTraceRun_candidate_prefix old current oldRegistered oldUnique registered state
      forest moved (Or.inr ⟨target, subtree⟩) parents incoming representation run,
    insertion_sourceRehangTraceRun_work old current oldValid valid oldRegistered oldUnique
      registered state forest moved source target adopted subtree parents single incoming
      representation incomingUnique run⟩

/-- The same all-outcome source execution bound for TREE deletion. -/
theorem deletion_sourceRehangTrace_exists_bounded (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (currentUnique : current.vertices.Nodup)
    (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (incoming : V → List V)
    (representation : ∀ node src, src ∈ incoming node ↔ current.edge src node = true)
    (incomingUnique : ∀ node, (incoming node).Nodup) :
    ∃ rows envelopes result,
      SourceRehangTraceRun old current oldRegistered oldUnique registered state forest moved
        region parents incoming representation rows envelopes result ∧
      SourceOutcomeEquivalent result
        (rehangStages old current oldRegistered oldUnique registered state forest moved region parents) ∧
      (∃ remaining, rows.filterMap (fun row => row.1) ++ remaining =
        repairCandidates old.jungle current.jungle state.headers
          (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) ∧
      sourceRepairSeedWork rows + sourceRepairBodyWork rows ≤
        2 * edgeCount current + 3 * (edgeCount current * jungleDepth current.jungle current.vertices) := by
  obtain ⟨rows, envelopes, result, run⟩ := sourceRehangTraceRun_exists old current oldRegistered
    oldUnique registered currentUnique state forest moved region parents incoming representation
  exact ⟨rows, envelopes, result, run,
    (sourceRehangTraceRun_reference old current oldRegistered oldUnique registered state forest
      moved region parents incoming representation run).1,
    sourceRehangTraceRun_candidate_prefix old current oldRegistered oldUnique registered state
      forest moved region parents incoming representation run,
    deletion_sourceRehangTraceRun_work old current oldValid valid oldRegistered oldUnique registered
      state forest moved region parents inclusion incoming representation incomingUnique run⟩

end LNF.Reducible
