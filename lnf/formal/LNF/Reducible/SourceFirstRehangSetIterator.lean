module

public import LNF.Reducible.SourceRepairSetIterator
import LNF.Reducible.InsertionCaptureAll

public section

/-! Predecessor-table iteration for BOTH actual first-rehang TREE branches.
Every existing live source execution admits the SAME physical scan
annotation, with allocated-slot total <= (d_current+2)*sum capacity(pred[v]).
No capacity-versus-degree, hash, heap-history or complete runtime bound is
assumed. Seedless repetitions and rejection prefixes remain unchanged. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceFirstRehangProgramRun_setIterator (old current : CollapseInputs V)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (tables : V → List (PythonSetSlot V))
    (representation : ∀ node source, source ∈ sourceSetIncoming tables node ↔ current.edge source node = true)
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
      SourceFirstRehangProgramRun current registered state.headers (sourceSetIncoming tables) representation
        state.types moved prepared.affected lookup starts sorted prepared.overlay proper rows envelopes result queries events →
      ∃ physical, SourceSetRepairTraceRun current registered state.headers tables representation
        (sorted ++ sourceRootCursorQueries current.jungle (.parents starts) []) prepared.overlay proper
        rows envelopes (result.map RepairResult.overlay) physical ∧
        sourceSetQuerySlots physical ≤ 2 * vertexWeightSum (sourceSetCapacity tables) current.vertices +
          closureRecordWork (sourceSetCapacity tables) envelopes := by
  dsimp only
  intro proper rows envelopes result queries events run
  have program := sourceFirstRehangProgramRun_queries current registered state.headers (sourceSetIncoming tables) representation
    state.types moved _ lookup starts sorted run
  have source := sourceRepairProgramRun_source current registered state.headers (sourceSetIncoming tables) representation program
  obtain ⟨physical, annotated⟩ := sourceRepairTraceRun_setIterator current registered state.headers tables representation source
  have slots := sourceSetRepairTraceRun_slots current registered state.headers tables representation annotated
  have heads := sourceFirstRehangProgramRun_weighted_heads old current oldRegistered oldUnique registered state forest moved keys keyRepresentation
    (sourceSetIncoming tables) representation lookup starts input sorted enumeration sorting (sourceSetCapacity tables)
  dsimp only at heads
  exact ⟨physical, annotated, Nat.le_trans slots (Nat.add_le_add_right (heads proper rows envelopes result queries events run) _)⟩

theorem deletion_sourceFirstRehangProgramRun_set_slots (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (tables : V → List (PythonSetSlot V))
    (representation : ∀ node source, source ∈ sourceSetIncoming tables node ↔ current.edge source node = true)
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
      SourceFirstRehangProgramRun current registered state.headers (sourceSetIncoming tables) representation
        state.types moved prepared.affected lookup starts sorted prepared.overlay proper rows envelopes result queries events →
      ∃ physical, SourceSetRepairTraceRun current registered state.headers tables representation
        (sorted ++ sourceRootCursorQueries current.jungle (.parents starts) []) prepared.overlay proper
        rows envelopes (result.map RepairResult.overlay) physical ∧
        sourceSetQuerySlots physical ≤ vertexWeightSum (sourceSetCapacity tables) current.vertices *
          (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  intro proper rows envelopes result queries events run
  obtain ⟨physical, annotated, budget⟩ := sourceFirstRehangProgramRun_setIterator old current oldRegistered oldUnique registered state forest moved
    keys keyRepresentation tables representation lookup starts input sorted enumeration sorting proper rows envelopes result queries events run
  have source := sourceSetRepairTraceRun_source current registered state.headers tables representation annotated
  have same := (sourceRepairTraceRun_same_initial current registered state.headers (sourceSetIncoming tables) representation source).2
  have structural := deletion_sourcePreparationProgram_structural_work old current oldValid valid oldRegistered oldUnique registered state forest moved
    region parents inclusion keys keyRepresentation proper (sorted ++ sourceRootCursorQueries current.jungle (.parents starts) [])
  have body : closureRecordWork (sourceSetCapacity tables) envelopes ≤
      vertexWeightSum (sourceSetCapacity tables) current.vertices * jungleDepth current.jungle current.vertices := by
    rw [same]
    exact structural.2 (sourceSetCapacity tables)
  refine ⟨physical, annotated, Nat.le_trans budget ?_⟩
  have summed := Nat.add_le_add_left body (2 * vertexWeightSum (sourceSetCapacity tables) current.vertices)
  rw [Nat.mul_add, Nat.mul_comm (vertexWeightSum (sourceSetCapacity tables) current.vertices) 2]
  simpa only [Nat.add_comm] using summed

theorem insertion_sourceFirstRehangProgramRun_weighted_envelopes (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (incoming : V → List V) (representation : ∀ node src, src ∈ incoming node ↔ current.edge src node = true)
    (lookup : V → Option (Option (Option V))) (parentRepresentation : SourceParentDictionary current.jungle lookup)
    (starts : List (Option V)) (parentEnumeration : starts.Perm (sourceParentsProgram lookup moved).1)
    (input sorted : List V)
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
      closureRecordWork weight envelopes ≤ vertexWeightSum weight current.vertices * jungleDepth current.jungle current.vertices := by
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
  have sourceRun := sourceRehangRepairProgramRun_source old current oldRegistered oldUnique registered state forest moved
    (Or.inr ⟨target, subtree⟩) parents incoming representation canonical
  have same := (sourceRepairTraceRun_same_initial current registered state.headers incoming representation sourceRun).2
  rw [same]
  exact repairStructuralTrace_weight_of_attempt_unique current registered state.headers _ _ _ weight
    (insertion_rehangAttemptTrace_heads_nodup old current oldValid valid oldRegistered oldUnique registered state forest moved
      source target adopted subtree parents single)

theorem insertion_sourceFirstRehangProgramRun_set_slots (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (tables : V → List (PythonSetSlot V))
    (representation : ∀ node src, src ∈ sourceSetIncoming tables node ↔ current.edge src node = true)
    (lookup : V → Option (Option (Option V))) (parentRepresentation : SourceParentDictionary current.jungle lookup)
    (starts : List (Option V)) (parentEnumeration : starts.Perm (sourceParentsProgram lookup moved).1)
    (input sorted : List V)
    (enumeration : input.Perm (sourceCandidateSet moved
      (sourcePreparationProgram old.jungle current.jungle state.headers
        (maintained_strict_headers old oldRegistered oldUnique state forest) state.types moved keys).affected))
    (sorting : SourceReverseSortRepresentation current.jungle input sorted) :
    let strict := maintained_strict_headers old oldRegistered oldUnique state forest
    let prepared := sourcePreparationProgram old.jungle current.jungle state.headers strict state.types moved keys
    ∀ (proper : ProperEffective current.jungle state.headers prepared.overlay)
      (rows : SourceQueryRows V) (envelopes : SourceQueryEnvelopes V) (result : Option (RepairResult V))
      (queries : List (List (SourceRepairEvent V))) (events : List (SourceFirstRehangEvent V)),
      SourceFirstRehangProgramRun current registered state.headers (sourceSetIncoming tables) representation
        state.types moved prepared.affected lookup starts sorted prepared.overlay proper rows envelopes result queries events →
      ∃ physical, SourceSetRepairTraceRun current registered state.headers tables representation
        (sorted ++ sourceRootCursorQueries current.jungle (.parents starts) []) prepared.overlay proper
        rows envelopes (result.map RepairResult.overlay) physical ∧
        sourceSetQuerySlots physical ≤ vertexWeightSum (sourceSetCapacity tables) current.vertices *
          (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  intro proper rows envelopes result queries events run
  obtain ⟨physical, annotated, budget⟩ := sourceFirstRehangProgramRun_setIterator old current oldRegistered oldUnique registered state forest moved
    keys keyRepresentation tables representation lookup starts input sorted enumeration sorting proper rows envelopes result queries events run
  have body := insertion_sourceFirstRehangProgramRun_weighted_envelopes old current oldValid valid oldRegistered oldUnique registered state forest moved
    source target adopted subtree parents single keys keyRepresentation (sourceSetIncoming tables) representation lookup parentRepresentation
    starts parentEnumeration input sorted enumeration sorting (sourceSetCapacity tables)
  dsimp only at body
  have bounded := body proper rows envelopes result queries events run
  refine ⟨physical, annotated, Nat.le_trans budget ?_⟩
  have summed := Nat.add_le_add_left bounded (2 * vertexWeightSum (sourceSetCapacity tables) current.vertices)
  rw [Nat.mul_add, Nat.mul_comm (vertexWeightSum (sourceSetCapacity tables) current.vertices) 2]
  simpa only [Nat.add_comm] using summed

end LNF.Reducible
