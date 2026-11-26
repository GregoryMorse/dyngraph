module

public import LNF.Reducible.SourceDeletionPreparation
import LNF.Reducible.SeedWorkBounds

public section

/-! TREE deletion follows the ACTUAL chosen parent-set order. Phase-local
uniqueness derives the raw 2n/2m budget; deletion's internally derived
capture uniqueness bounds the SAME source envelopes by d/md. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceRepairProgramRun_degree_prefix (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {overlay : Overlay V} {proper : ProperEffective I.jungle headers overlay}
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {queries : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates overlay proper rows envelopes result queries) :
    sourceRepairHeadWork I rows ≤ degreeWork I candidates := by
  have source := sourceRepairProgramRun_source I registered headers incoming representation run
  obtain ⟨remaining, queryPrefix⟩ := sourceRepairTraceRun_candidate_prefix I registered headers incoming representation source
  rw [sourceRepairTraceRun_headings I registered headers incoming representation source] at queryPrefix
  rw [sourceRepairTraceRun_head_work I registered headers incoming representation source]
  have weight : vertexWeightSum (inDegree I) (realRecordHeads envelopes) ≤ vertexWeightSum (inDegree I) candidates := by
    rw [← queryPrefix, vertexWeightSum_append]
    exact Nat.le_add_right _ _
  simpa only [degreeWork, vertexWeightSum] using weight

theorem sourceFirstRehangProgramRun_degree_budget (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (lookup : V → Option (Option (Option V))) (starts : List (Option V)) (input sorted : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input sorted) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay)
      (rows : SourceQueryRows V) (envelopes : SourceQueryEnvelopes V) (result : Option (RepairResult V))
      (queries : List (List (SourceRepairEvent V))) (events : List (SourceFirstRehangEvent V)),
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events →
      rows.length ≤ 2 * old.vertices.length ∧ sourceRepairHeadWork current rows ≤ 2 * edgeCount current := by
  dsimp only
  intro proper rows envelopes result queries events run
  have program := sourceFirstRehangProgramRun_queries current registered state.headers incoming representation state.types moved _ lookup starts sorted run
  have order := sourcePreparedCandidateProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation input sorted enumeration sorting
  change sorted = _ at order
  have firstUnique : sorted.Nodup := by
    rw [order]
    exact recomputeCandidates_nodup current.jungle old.vertices moved _ oldUnique
  have firstLength : sorted.length ≤ old.vertices.length := firstUnique.length_le_of_subset (fun node _ => oldRegistered node)
  have rootUnique := sourceRootCursorQueries_nodup current.jungle starts
  have rootLength := rootUnique.length_le_of_subset (fun node _ => oldRegistered node)
  have firstDegree := degreeWork_le_edges_of_nodup current sorted firstUnique (fun node _ => registered node)
  have rootDegree := degreeWork_le_edges_of_nodup current (sourceRootCursorQueries current.jungle (.parents starts) []) rootUnique
    (fun node _ => registered node)
  have size := (sourceRepairProgramRun_rows current registered state.headers incoming representation program).2
  have degree := sourceRepairProgramRun_degree_prefix current registered state.headers incoming representation program
  simp only [List.length_append, degreeWork_append] at size degree
  exact ⟨by omega, by omega⟩

theorem deletion_sourceFirstRehangProgramRun_work (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (movedUnique : moved.Nodup)
    (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (incomingUnique : ∀ node, (incoming node).Nodup)
    (lookup : V → Option (Option (Option V))) (parentRepresentation : SourceParentDictionary current.jungle lookup)
    (starts : List (Option V)) (parentEnumeration : starts.Perm (sourceParentsProgram lookup moved).1)
    (input sorted : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input sorted) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let nA := if affected = [] then moved.length else old.vertices.length
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay)
      (rows : SourceQueryRows V) (envelopes : SourceQueryEnvelopes V) (result : Option (RepairResult V))
      (queries : List (List (SourceRepairEvent V))) (events : List (SourceFirstRehangEvent V)),
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events →
      (∀ node, bodyIncidence envelopes node ≤ parentDepth current.jungle (some node)) ∧
      closureRecordWork (inDegree current) envelopes ≤ edgeCount current * jungleDepth current.jungle current.vertices ∧
      sourceRepairProgramTotal queries ≤ 36 * old.vertices.length + 120 * edgeCount current +
        152 * edgeCount current * jungleDepth current.jungle current.vertices +
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices ∧
      (sourcePreparedFirstRehangEvents old.jungle current.jungle state.headers strict state.types moved keys input sorted events).length ≤
        (13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old.jungle old.vertices +
          28 * nA * jungleDepth old.jungle old.vertices) + (19 + 11 * moved.length + 31 * old.vertices.length) +
        (36 * old.vertices.length + 120 * edgeCount current +
          152 * edgeCount current * jungleDepth current.jungle current.vertices +
          25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices) := by
  dsimp only
  intro proper rows envelopes result queries events run
  have program := sourceFirstRehangProgramRun_queries current registered state.headers incoming representation state.types moved _ lookup starts sorted run
  have source := sourceRepairProgramRun_source current registered state.headers incoming representation program
  have same := (sourceRepairTraceRun_same_initial current registered state.headers incoming representation source).2
  have structural := deletion_sourcePreparationProgram_structural_work old current oldValid valid oldRegistered oldUnique registered state forest moved
    region parents inclusion keys keyRepresentation proper (sorted ++ sourceRootCursorQueries current.jungle (.parents starts) [])
  have incidence : ∀ node, bodyIncidence envelopes node ≤ parentDepth current.jungle (some node) := by
    rw [same]
    exact structural.1
  have body : closureRecordWork (inDegree current) envelopes ≤ edgeCount current * jungleDepth current.jungle current.vertices := by
    rw [same]
    simpa only [edgeCount, degreeWork, vertexWeightSum] using structural.2 (inDegree current)
  have budget := sourceFirstRehangProgramRun_degree_budget old current oldRegistered oldUnique registered state forest moved keys keyRepresentation
    incoming representation lookup starts input sorted enumeration sorting proper rows envelopes result queries events run
  have work := sourceRepairProgramRun_work current valid registered state.headers incoming representation incomingUnique program
  have climbs := Nat.mul_le_mul_right (jungleDepth current.jungle current.vertices) (Nat.mul_le_mul_left 50 budget.2)
  have scaled := Nat.mul_le_mul_left (52 + 25 * jungleDepth current.jungle current.vertices) body
  have reorder : 25 * jungleDepth current.jungle current.vertices * (edgeCount current * jungleDepth current.jungle current.vertices) =
      25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm (jungleDepth current.jungle current.vertices) (edgeCount current)]
  simp only [Nat.add_mul, reorder] at scaled
  have queryBound : sourceRepairProgramTotal queries ≤ 36 * old.vertices.length + 120 * edgeCount current +
      152 * edgeCount current * jungleDepth current.jungle current.vertices +
      25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices := by
    have rowBudget := budget.1
    have headBudget := budget.2
    simp only [Nat.add_mul, Nat.mul_assoc] at work climbs scaled ⊢
    omega
  have overhead := sourcePreparedFirstRehangProgram_overhead old current oldRegistered oldUnique registered state forest moved movedUnique keys keyRepresentation
    incoming representation lookup parentRepresentation starts parentEnumeration input sorted enumeration sorting
  dsimp only at overhead
  have generated := overhead proper rows envelopes result queries events run
  exact ⟨incidence, body, queryBound, Nat.le_trans generated (Nat.add_le_add_left queryBound _)⟩

end LNF.Reducible
