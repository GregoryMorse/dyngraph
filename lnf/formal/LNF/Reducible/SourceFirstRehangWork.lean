module

public import LNF.Reducible.SourceFirstRehangProgram
import LNF.Reducible.InsertionAdoptedWalk

public section

/-! Whole first-rehang generated-event overhead, including constructed
preparation, union/key APIs, conditional parent construction, live root
control and final demotions. The insertion bridge derives the SAME old
canonical query chronology for EVERY legal physical parent enumeration. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourcePreparedFirstRehangEvents (old new : Jungle V) (headers : V → Option V)
    (strict : StrictHeaders old headers) (types : V → LoopType) (moved : List V) (keys : List (Option V))
    (input sorted : List V) (events : List (SourceFirstRehangEvent V)) : List (SourceFirstRehangEvent V) :=
  let prepared := sourcePreparationProgram old new headers strict types moved keys
  prepared.events.map .preparation ++
    (sourceCandidateProgram moved prepared.affected input sorted).2.map .candidate ++ events

theorem sourcePreparedFirstRehangProgram_overhead (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (movedUnique : moved.Nodup)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V) (representation : ∀ node source, source ∈ incoming node ↔ current.edge source node = true)
    (lookup : V → Option (Option (Option V))) (parentRepresentation : SourceParentDictionary current.jungle lookup)
    (starts : List (Option V)) (parentEnumeration : starts.Perm (sourceParentsProgram lookup moved).1)
    (input sorted : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input sorted)
 :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let nA := if affected = [] then moved.length else old.vertices.length
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay)
      (rows : SourceQueryRows V) (envelopes : SourceQueryEnvelopes V) (result : Option (RepairResult V))
      (queries : List (List (SourceRepairEvent V))) (events : List (SourceFirstRehangEvent V)),
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events →
      (sourcePreparedFirstRehangEvents old.jungle current.jungle state.headers strict state.types moved keys input sorted events).length ≤
        (13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old.jungle old.vertices +
          28 * nA * jungleDepth old.jungle old.vertices) +
        (19 + 11 * moved.length + 31 * old.vertices.length) + sourceRepairProgramTotal queries := by
  dsimp only
  intro proper rows envelopes result queries events run
  have prep := sourceMaintainedPreparationProgram_work old current oldRegistered oldUnique state forest moved movedUnique keys keyRepresentation
  dsimp only at prep
  have candidates := sourcePreparedCandidateProgram_work old current oldRegistered oldUnique state forest moved keys keyRepresentation input sorted enumeration
  dsimp only at candidates
  have firstOrder := sourcePreparedCandidateProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation input sorted enumeration sorting
  change sorted = _ at firstOrder
  have firstSize := recomputeCandidates_length_le_vertices current.jungle old.vertices moved
    (affectedSet old.jungle current.jungle state.headers
      (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved) oldUnique
  rw [← firstOrder] at firstSize
  have affected := (sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).1
  have affectedSize := affected.length_eq
  have affectedBound := (affectedSet_nodup old.jungle current.jungle state.headers
    (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved oldUnique).length_le_of_subset
    (fun node _ => oldRegistered node)
  have roots := sourceRootCursorQueries_represents current.jungle lookup parentRepresentation old.vertices moved oldRegistered oldUnique starts parentEnumeration
  have rootSize := roots.length_eq
  have rootBound := reattachmentCandidates_length_le_vertices current.jungle old.vertices moved oldRegistered
  have startSize := parentEnumeration.length_eq
  have startBound := sourceParentsProgram_length lookup moved
  have recordBound :
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).overlay.records.length ≤ old.vertices.length := by
    rw [(sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).2]
    exact Nat.le_trans (clearingOverlay_write_count_le_selected old.jungle current.jungle state.headers _ old.vertices moved _)
      ((clearingVertices_nodup old.vertices moved _ oldUnique movedUnique).length_le_of_subset (fun node _ => oldRegistered node))
  have control := sourceFirstRehangProgramRun_work current registered state.headers incoming representation state.types moved _ lookup starts sorted run
  simp only [sourcePreparedFirstRehangEvents, List.length_append, List.length_map]
  omega

theorem insertion_sourceRootCursorQueries_same (J : Jungle V) (vertices moved : List V)
    (registered : ∀ node, node ∈ vertices) (unique : vertices.Nodup)
    (source target : V) (adopted : J.realTreeEdge source target) (subtree : ∀ node, node ∈ moved ↔ J.Anc target node)
    (lookup : V → Option (Option (Option V))) (representation : SourceParentDictionary J lookup)
    (starts : List (Option V)) (enumeration : starts.Perm (sourceParentsProgram lookup moved).1) :
    sourceRootCursorQueries J (.parents starts) [] = reattachmentCandidates J vertices moved := by
  have parents := (enumeration.filterMap id).trans (sourceParentsProgram_represents J lookup representation vertices moved registered unique)
  have singleton := insertion_reattachment_parents_single J vertices moved registered unique source target adopted subtree
  rw [singleton] at parents
  have realOrder := parents.eq_singleton
  rw [sourceRootCursorQueries_parents, realOrder, reattachmentCandidates, singleton]

theorem sourceRepairProgramRun_initial_eq (I : CollapseInputs V) (registered : ∀ node, node ∈ I.vertices)
    (headers : V → Option V) (incoming : V → List V)
    (representation : ∀ node source, source ∈ incoming node ↔ I.edge source node = true)
    {flags : List Bool} {candidates : List V} {left right : Overlay V}
    {proper : ProperEffective I.jungle headers left} (same : left = right)
    (rightProper : ProperEffective I.jungle headers right)
    {rows : SourceQueryRows V} {envelopes : SourceQueryEnvelopes V} {result : Option (Overlay V)}
    {queries : List (List (SourceRepairEvent V))}
    (run : SourceRepairProgramRun I registered headers incoming representation flags candidates left proper rows envelopes result queries) :
    SourceRepairProgramRun I registered headers incoming representation flags candidates right rightProper rows envelopes result queries := by
  cases same
  exact run

theorem insertion_sourceFirstRehangProgramRun_work (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (movedUnique : moved.Nodup) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V) (representation : ∀ node src, src ∈ incoming node ↔ current.edge src node = true)
    (incomingUnique : ∀ node, (incoming node).Nodup)
    (lookup : V → Option (Option (Option V))) (parentRepresentation : SourceParentDictionary current.jungle lookup)
    (starts : List (Option V)) (parentEnumeration : starts.Perm (sourceParentsProgram lookup moved).1)
    (input sorted : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input sorted)
 :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    let affected := affectedSet old.jungle current.jungle state.headers strict state.types old.vertices moved
    let nA := if affected = [] then moved.length else old.vertices.length
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay)
      (rows : SourceQueryRows V) (envelopes : SourceQueryEnvelopes V) (result : Option (RepairResult V))
      (queries : List (List (SourceRepairEvent V))) (events : List (SourceFirstRehangEvent V)),
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events →
      sourceRepairProgramTotal queries ≤ 36 * old.vertices.length + 120 * edgeCount current +
        152 * edgeCount current * jungleDepth current.jungle current.vertices +
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices ∧
      (sourcePreparedFirstRehangEvents old.jungle current.jungle state.headers strict state.types moved keys input sorted events).length ≤
        (13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old.jungle old.vertices +
          28 * nA * jungleDepth old.jungle old.vertices) +
        (19 + 11 * moved.length + 31 * old.vertices.length) +
        (36 * old.vertices.length + 120 * edgeCount current +
          152 * edgeCount current * jungleDepth current.jungle current.vertices +
          25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices) := by
  dsimp only
  intro proper rows envelopes result queries events run
  have flattened := sourceFirstRehangProgramRun_queries current registered state.headers incoming representation state.types moved _ lookup starts sorted run
  have firstOrder := sourcePreparedCandidateProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation input sorted enumeration sorting
  change sorted = _ at firstOrder
  have rootOrder := insertion_sourceRootCursorQueries_same current.jungle old.vertices moved oldRegistered oldUnique source target adopted subtree
    lookup parentRepresentation starts parentEnumeration
  have overlay := (sourceMaintainedPreparationProgram_value old current oldRegistered oldUnique state forest moved keys keyRepresentation).2
  rw [firstOrder, rootOrder] at flattened
  have canonical : SourceRehangRepairProgramRun old current oldRegistered oldUnique registered state forest moved
      (Or.inr ⟨target, subtree⟩) parents incoming representation rows envelopes (result.map RepairResult.overlay) queries := by
    unfold SourceRehangRepairProgramRun rehangSeedProgramFlags repairCandidates
    exact sourceRepairProgramRun_initial_eq current registered state.headers incoming representation overlay _ flattened
  have queryBound := insertion_sourceRehangRepairProgramRun_work old current oldValid valid oldRegistered oldUnique registered state forest moved
    source target adopted subtree parents single incoming representation incomingUnique canonical
  have overhead := sourcePreparedFirstRehangProgram_overhead old current oldRegistered oldUnique registered state forest moved movedUnique keys keyRepresentation
    incoming representation lookup parentRepresentation starts parentEnumeration input sorted enumeration sorting
  dsimp only at overhead
  have generated := overhead proper rows envelopes result queries events run
  exact ⟨queryBound, Nat.le_trans generated (Nat.add_le_add_left queryBound _)⟩

end LNF.Reducible
