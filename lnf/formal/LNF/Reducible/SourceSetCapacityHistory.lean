module

public import LNF.PythonSetMutation
public import LNF.Reducible.SourceFirstRehangSetIterator

public section

/-! Physical table metadata matched to its constructor/add/discard branch
history. Historical peak is COMPUTED from those literal metadata steps,
not supplied as a desired cost/density bound. This closes the conditional
capacity arithmetic on the SAME first-rehang scans. Complete probe/rehash
and graph-object lifecycle realization are still separate obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def SourceSetHistoryRepresentation (tables : V → List (PythonSetSlot V))
    (histories : V → List PythonSetMutationBranch) : Prop :=
  ∀ node, (tables node).length = (pythonSetMetadataHistory (histories node)).finalState.capacity ∧
    (pythonSetKeys (tables node)).length = (pythonSetMetadataHistory (histories node)).finalState.used ∧
    pythonSetFilledSlots (tables node) = (pythonSetMetadataHistory (histories node)).finalState.filled

@[expose] def sourceSetHistoricalPeak (histories : V → List PythonSetMutationBranch) (node : V) : Nat :=
  (pythonSetMetadataHistory (histories node)).peakUsed

@[expose] def sourceSetHistoricalCapacityBound (vertices : List V) (histories : V → List PythonSetMutationBranch) : Nat :=
  vertices.length * 8 + vertexWeightSum (sourceSetHistoricalPeak histories) vertices * 8

theorem sourceSetHistoryRepresentation_capacity (tables : V → List (PythonSetSlot V))
    (histories : V → List PythonSetMutationBranch) (history : SourceSetHistoryRepresentation tables histories) (node : V) :
    sourceSetCapacity tables node ≤ 8 + 8 * sourceSetHistoricalPeak histories node := by
  change (tables node).length ≤ _
  rw [(history node).1]
  exact pythonSetMetadataHistory_capacity (histories node)

theorem sourceSetHistoryRepresentation_virgin (tables : V → List (PythonSetSlot V))
    (histories : V → List PythonSetMutationBranch) (history : SourceSetHistoryRepresentation tables histories) (node : V) :
    PythonSetSlot.empty ∈ tables node := by
  have valid := pythonSetMetadataHistory_valid (histories node)
  have space := valid.2.1
  rw [← (history node).2.2, ← (history node).1] at space
  exact pythonSetFilledSlots_virgin (tables node) space

theorem sourceSetHistoryRepresentation_sum (vertices : List V) (tables : V → List (PythonSetSlot V))
    (histories : V → List PythonSetMutationBranch) (history : SourceSetHistoryRepresentation tables histories) :
    vertexWeightSum (sourceSetCapacity tables) vertices ≤ sourceSetHistoricalCapacityBound vertices histories := by
  calc
    vertexWeightSum (sourceSetCapacity tables) vertices ≤
        vertexWeightSum (fun node => 8 + sourceSetHistoricalPeak histories node * 8) vertices := by
      apply vertexWeightSum_mono
      intro node _
      simpa only [Nat.mul_comm] using sourceSetHistoryRepresentation_capacity tables histories history node
    _ = sourceSetHistoricalCapacityBound vertices histories := by
      rw [vertexWeightSum_add, vertexWeightSum_mul_right]
      have constant := vertexWeightSum_mul_right (fun _ : V => 1) 8 vertices
      simp only [Nat.one_mul, vertexWeightSum_one] at constant
      rw [constant]
      rfl

theorem deletion_sourceFirstRehangProgramRun_set_slots_from_history (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (region : SubtreeRegion old.jungle current.jungle (fun node => node ∈ moved))
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (inclusion : ∀ source target, current.edge source target = true → old.edge source target = true)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (tables : V → List (PythonSetSlot V))
    (histories : V → List PythonSetMutationBranch) (history : SourceSetHistoryRepresentation tables histories)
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
        sourceSetQuerySlots physical ≤ sourceSetHistoricalCapacityBound current.vertices histories *
          (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  intro proper rows envelopes result queries events run
  obtain ⟨physical, annotated, slots⟩ := deletion_sourceFirstRehangProgramRun_set_slots old current oldValid valid oldRegistered oldUnique registered state forest moved
    region parents inclusion keys keyRepresentation tables representation lookup starts input sorted enumeration sorting proper rows envelopes result queries events run
  have allocated := sourceSetHistoryRepresentation_sum current.vertices tables histories history
  exact ⟨physical, annotated, Nat.le_trans slots (Nat.mul_le_mul_right (jungleDepth current.jungle current.vertices + 2) allocated)⟩

theorem insertion_sourceFirstRehangProgramRun_set_slots_from_history (old current : CollapseInputs V)
    (oldValid : ValidInput old) (valid : ValidInput current)
    (oldRegistered : ∀ node, node ∈ old.vertices) (oldUnique : old.vertices.Nodup)
    (registered : ∀ node, node ∈ current.vertices) (state : MaintainedState V) (forest : ForestExact old state)
    (moved : List V) (source target : V) (adopted : current.jungle.realTreeEdge source target)
    (subtree : ∀ node, node ∈ moved ↔ current.jungle.Anc target node)
    (parents : ∀ node, node ∉ moved → old.jungle.parent node = current.jungle.parent node)
    (single : ∀ a b, current.edge a b = if a = source ∧ b = target then true else old.edge a b)
    (keys : List (Option V)) (keyRepresentation : SourceHeaderDictionaryKeys old.vertices keys)
    (tables : V → List (PythonSetSlot V))
    (histories : V → List PythonSetMutationBranch) (history : SourceSetHistoryRepresentation tables histories)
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
        sourceSetQuerySlots physical ≤ sourceSetHistoricalCapacityBound current.vertices histories *
          (jungleDepth current.jungle current.vertices + 2) := by
  dsimp only
  intro proper rows envelopes result queries events run
  obtain ⟨physical, annotated, slots⟩ := insertion_sourceFirstRehangProgramRun_set_slots old current oldValid valid oldRegistered oldUnique registered state forest moved
    source target adopted subtree parents single keys keyRepresentation tables representation lookup parentRepresentation starts parentEnumeration input sorted enumeration sorting proper rows envelopes result queries events run
  have allocated := sourceSetHistoryRepresentation_sum current.vertices tables histories history
  exact ⟨physical, annotated, Nat.le_trans slots (Nat.mul_le_mul_right (jungleDepth current.jungle current.vertices + 2) allocated)⟩

end LNF.Reducible
