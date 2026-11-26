module

public import LNF.Reducible.SourceFirstRehangDeletionWork

public section

/-! A shared graph-defined maximum bound for all complete first-rehang
generated events. This arithmetic covers API/scalar/helper/logical-item
counts; physical Python builtin implementation costs remain separate. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

def sourceFirstRehangGraphBound (n m d : Nat) : Nat :=
  32 + 84 * n + 46 * n * d + 120 * m + 152 * m * d + 25 * m * d * d

theorem sourceFirstRehangWork_maximum (old current : CollapseInputs V)
    (registered : ∀ node, node ∈ old.vertices) (moved : List V) (movedUnique : moved.Nodup) (affected : List V) :
    let nA := if affected = [] then moved.length else old.vertices.length
    (13 + moved.length + 5 * nA + 18 * moved.length * jungleDepth old.jungle old.vertices +
      28 * nA * jungleDepth old.jungle old.vertices) + (19 + 11 * moved.length + 31 * old.vertices.length) +
      (36 * old.vertices.length + 120 * edgeCount current +
        152 * edgeCount current * jungleDepth current.jungle current.vertices +
        25 * edgeCount current * jungleDepth current.jungle current.vertices * jungleDepth current.jungle current.vertices) ≤
    sourceFirstRehangGraphBound old.vertices.length (sourceRehangMaximumEdges old current) (sourceRehangMaximumDepth old current) := by
  dsimp only
  have movedCount := movedUnique.length_le_of_subset (fun node _ => registered node)
  have clearingCount : (if affected = [] then moved.length else old.vertices.length) ≤ old.vertices.length := by
    split <;> omega
  have oldDepth : jungleDepth old.jungle old.vertices ≤ sourceRehangMaximumDepth old current := Nat.le_max_left _ _
  have currentDepth : jungleDepth current.jungle current.vertices ≤ sourceRehangMaximumDepth old current := Nat.le_max_right _ _
  have edges : edgeCount current ≤ sourceRehangMaximumEdges old current := Nat.le_max_right _ _
  have discovery := Nat.mul_le_mul (Nat.mul_le_mul_left 18 movedCount) oldDepth
  have clearing := Nat.mul_le_mul (Nat.mul_le_mul_left 28 clearingCount) oldDepth
  have adjacency := Nat.mul_le_mul_left 120 edges
  have queries := Nat.mul_le_mul (Nat.mul_le_mul_left 152 edges) currentDepth
  have closures := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 25 edges) currentDepth) currentDepth
  simp only [sourceFirstRehangGraphBound, Nat.mul_assoc] at discovery clearing adjacency queries closures ⊢
  omega

theorem sourceFirstRehangGraphBound_coarse (n m d : Nat) (nPositive : 0 < n) (depthPositive : 0 < d) :
    sourceFirstRehangGraphBound n m d ≤ 297 * (n * d + m * d * d) := by
  have depthOne : 1 ≤ d := by omega
  have nBound := Nat.mul_le_mul_left n depthOne
  have mDepth := Nat.mul_le_mul_left m depthOne
  have mSquare := Nat.mul_le_mul_left (m * d) depthOne
  have positive := Nat.mul_pos nPositive depthPositive
  simp only [Nat.mul_one] at nBound mDepth mSquare
  have mBound := Nat.le_trans mDepth mSquare
  simp only [sourceFirstRehangGraphBound, Nat.mul_add, Nat.mul_assoc] at nBound mDepth mSquare mBound ⊢
  omega

theorem sourceFirstRehangMaximumBound_coarse (old current : CollapseInputs V)
    (registered : ∀ node, node ∈ old.vertices) (node : V) :
    sourceFirstRehangGraphBound old.vertices.length (sourceRehangMaximumEdges old current) (sourceRehangMaximumDepth old current) ≤
      297 * (old.vertices.length * sourceRehangMaximumDepth old current +
        sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current * sourceRehangMaximumDepth old current) := by
  have nPositive : 0 < old.vertices.length := by
    cases vertices : old.vertices with
    | nil => have included := registered node; rw [vertices] at included; cases included
    | cons head rest => simp [vertices]
  have depthPositive : 0 < sourceRehangMaximumDepth old current :=
    Nat.lt_of_lt_of_le (jungleDepth_positive old.jungle old.vertices (registered node)) (Nat.le_max_left _ _)
  exact sourceFirstRehangGraphBound_coarse _ _ _ nPositive depthPositive

theorem deletion_sourcePreparedFirstRehangProgram_exists_bounded (old current : CollapseInputs V)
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
    ∃ (proper : ProperEffective current.jungle state.headers prepared.overlay), ∃ rows envelopes result queries events,
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events ∧
      (∀ node, bodyIncidence envelopes node ≤ parentDepth current.jungle (some node)) ∧
      closureRecordWork (inDegree current) envelopes ≤ edgeCount current * jungleDepth current.jungle current.vertices ∧
      (sourcePreparedFirstRehangEvents old.jungle current.jungle state.headers strict state.types moved keys input sorted events).length ≤
        sourceFirstRehangGraphBound old.vertices.length (sourceRehangMaximumEdges old current) (sourceRehangMaximumDepth old current) ∧
      (sourcePreparedFirstRehangEvents old.jungle current.jungle state.headers strict state.types moved keys input sorted events).length ≤
        297 * (old.vertices.length * sourceRehangMaximumDepth old current +
          sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current * sourceRehangMaximumDepth old current) := by
  dsimp only
  obtain ⟨proper, rows, envelopes, result, queries, events, run, firstOrder, rootSet⟩ := sourcePreparedFirstRehangProgram_exists old current
    oldRegistered oldUnique registered state forest moved region parents keys keyRepresentation incoming representation
    lookup parentRepresentation starts parentEnumeration input sorted enumeration sorting
  have bounds := deletion_sourceFirstRehangProgramRun_work old current oldValid valid oldRegistered oldUnique registered state forest moved movedUnique
    region parents inclusion keys keyRepresentation incoming representation incomingUnique lookup parentRepresentation starts parentEnumeration
    input sorted enumeration sorting proper rows envelopes result queries events run
  have maximum := sourceFirstRehangWork_maximum old current oldRegistered moved movedUnique
    (affectedSet old.jungle current.jungle state.headers (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)
  have generated := Nat.le_trans bounds.2.2.2 maximum
  have inhabited : Nonempty V := by
    rcases region with ⟨root, subtree⟩ | ⟨root, subtree⟩ <;> exact ⟨root⟩
  obtain ⟨node⟩ := inhabited
  have coarse := sourceFirstRehangMaximumBound_coarse old current oldRegistered node
  exact ⟨proper, rows, envelopes, result, queries, events, run, bounds.1, bounds.2.1, generated, Nat.le_trans generated coarse⟩

theorem insertion_sourcePreparedFirstRehangProgram_exists_bounded (old current : CollapseInputs V)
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
    (sorting : SourceReverseSortRepresentation current.jungle input sorted) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∃ (proper : ProperEffective current.jungle state.headers prepared.overlay), ∃ rows envelopes result queries events,
      SourceFirstRehangProgramRun current registered state.headers incoming representation state.types moved prepared.affected lookup starts sorted
        prepared.overlay proper rows envelopes result queries events ∧
      (sourcePreparedFirstRehangEvents old.jungle current.jungle state.headers strict state.types moved keys input sorted events).length ≤
        sourceFirstRehangGraphBound old.vertices.length (sourceRehangMaximumEdges old current) (sourceRehangMaximumDepth old current) ∧
      (sourcePreparedFirstRehangEvents old.jungle current.jungle state.headers strict state.types moved keys input sorted events).length ≤
        297 * (old.vertices.length * sourceRehangMaximumDepth old current +
          sourceRehangMaximumEdges old current * sourceRehangMaximumDepth old current * sourceRehangMaximumDepth old current) := by
  dsimp only
  obtain ⟨proper, rows, envelopes, result, queries, events, run, firstOrder, rootSet⟩ := sourcePreparedFirstRehangProgram_exists old current
    oldRegistered oldUnique registered state forest moved (Or.inr ⟨target, subtree⟩) parents keys keyRepresentation incoming representation
    lookup parentRepresentation starts parentEnumeration input sorted enumeration sorting
  have bounds := insertion_sourceFirstRehangProgramRun_work old current oldValid valid oldRegistered oldUnique registered state forest moved movedUnique
    source target adopted subtree parents single keys keyRepresentation incoming representation incomingUnique lookup parentRepresentation starts parentEnumeration
    input sorted enumeration sorting proper rows envelopes result queries events run
  have maximum := sourceFirstRehangWork_maximum old current oldRegistered moved movedUnique
    (affectedSet old.jungle current.jungle state.headers (maintained_strict_headers old oldRegistered oldUnique state forest) state.types old.vertices moved)
  have generated := Nat.le_trans bounds.2 maximum
  have coarse := sourceFirstRehangMaximumBound_coarse old current oldRegistered source
  exact ⟨proper, rows, envelopes, result, queries, events, run, generated, Nat.le_trans generated coarse⟩

end LNF.Reducible
