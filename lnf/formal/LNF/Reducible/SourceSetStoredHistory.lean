module

public import LNF.Reducible.SourceSetStoredFields

public section

/-! The request driver reads/writes explicit stored counters. Array/count
agreement is established at birth and preserved through actual calls,
including the final allocation failure. Projection retains SAME queries,
branches, arrays, lookup/rehash costs and outcome. Metadata/history and
peak-capacity matching follow, rather than being assumed for current tables.
Graph-object/type/hash/heap/alias/refcount/vendor realization remains open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

inductive SourceSetStoredOutcome (V : Type u) where
  | finished (state : SourceSetStoredState V)
  | memoryError (before after : SourceSetStoredState V)

@[expose] def sourceSetStoredPrefix : SourceSetStoredOutcome V → SourceSetStoredState V
  | .finished state | .memoryError state _ => state

@[expose] def sourceSetStoredReturned : SourceSetStoredOutcome V → SourceSetStoredState V
  | .finished state | .memoryError _ state => state

def sourceSetStoredArrayOutcome : SourceSetStoredOutcome V → SourceSetCallsOutcome V
  | .finished state => .finished state.array
  | .memoryError before after => .memoryError before.array after.array

inductive SourceSetStoredCallsRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) :
    List (SourceSetRequest V) → SourceSetStoredState V → List PythonSetMutationBranch → SourceSetStoredOutcome V → List SourceSetCallCost → Prop where
  | done (state : SourceSetStoredState V) : SourceSetStoredCallsRun elementBytes hash hashWord [] state [] (.finished state) []
  | next {request : SourceSetRequest V} {rest : List (SourceSetRequest V)} {state nextState : SourceSetStoredState V}
      {branch : PythonSetMutationBranch} {cost : SourceSetCallCost} {branches : List PythonSetMutationBranch}
      {outcome : SourceSetStoredOutcome V} {costs : List SourceSetCallCost} :
      SourceSetStoredCallRun elementBytes hash hashWord request.malloc request.query request.identity request.adding state (some branch) nextState cost →
      SourceSetStoredCallsRun elementBytes hash hashWord rest nextState branches outcome costs →
      SourceSetStoredCallsRun elementBytes hash hashWord (request :: rest) state (branch :: branches) outcome (cost :: costs)
  | memoryError {request : SourceSetRequest V} {rest : List (SourceSetRequest V)} {state result : SourceSetStoredState V} {cost : SourceSetCallCost} :
      SourceSetStoredCallRun elementBytes hash hashWord request.malloc request.query request.identity request.adding state none result cost →
      SourceSetStoredCallsRun elementBytes hash hashWord (request :: rest) state [] (.memoryError state result) [cost]

theorem sourceSetStoredCallsRun_project (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {state : SourceSetStoredState V} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetStoredOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetStoredCallsRun elementBytes hash hashWord requests state branches outcome costs) :
    SourceSetStoredMatches state → SourceSetArrayAllocationValid elementBytes state.array →
    PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries) →
    SourceSetCallsRun elementBytes hash hashWord requests state.array branches (sourceSetStoredArrayOutcome outcome) costs := by
  induction run with
  | done => intro _ _ _; exact .done _
  | @memoryError request rest state result cost call =>
    intro countMatch _ _
    exact .memoryError (sourceSetStoredCallRun_project elementBytes hash hashWord request.malloc request.query request.identity call countMatch)
  | @next request rest state nextState branch cost branches outcome costs call tail ih =>
    intro countMatch allocation metadata
    have raw := sourceSetStoredCallRun_project elementBytes hash hashWord request.malloc request.query request.identity call countMatch
    have nextMatch := sourceSetStoredCallRun_matches elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call countMatch allocation metadata
    have nextAllocation := sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord request.malloc request.query request.identity raw allocation
    have nextMetadata := sourceSetMutationCallRun_metadata_valid elementBytes pointerBytes hash hashWord request.malloc request.query request.identity raw allocation metadata
    exact .next raw (ih nextMatch nextAllocation nextMetadata)

theorem sourceSetStoredCallsRun_matches (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {state : SourceSetStoredState V} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetStoredOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetStoredCallsRun elementBytes hash hashWord requests state branches outcome costs) :
    SourceSetStoredMatches state → SourceSetArrayAllocationValid elementBytes state.array →
    PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries) →
    SourceSetStoredMatches (sourceSetStoredPrefix outcome) ∧ SourceSetStoredMatches (sourceSetStoredReturned outcome) := by
  induction run with
  | done => intro countMatch _ _; exact ⟨countMatch, countMatch⟩
  | @memoryError request rest state result cost call =>
    intro countMatch allocation metadata
    exact ⟨countMatch, sourceSetStoredCallRun_matches elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call countMatch allocation metadata⟩
  | @next request rest state nextState branch cost branches outcome costs call tail ih =>
    intro countMatch allocation metadata
    have raw := sourceSetStoredCallRun_project elementBytes hash hashWord request.malloc request.query request.identity call countMatch
    exact ih
      (sourceSetStoredCallRun_matches elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call countMatch allocation metadata)
      (sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord request.malloc request.query request.identity raw allocation)
      (sourceSetMutationCallRun_metadata_valid elementBytes pointerBytes hash hashWord request.malloc request.query request.identity raw allocation metadata)

theorem sourceSetStoredCallsRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64)
    (requests : List (SourceSetRequest V)) (state : SourceSetStoredState V)
    (countMatch : SourceSetStoredMatches state) (allocation : SourceSetArrayAllocationValid elementBytes state.array)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.array.entries)) :
    ∃ branches outcome costs, SourceSetStoredCallsRun elementBytes hash hashWord requests state branches outcome costs := by
  induction requests generalizing state with
  | nil => exact ⟨[], .finished state, [], .done state⟩
  | cons request rest ih =>
    obtain ⟨answer, result, cost, call⟩ := sourceSetStoredCallRun_exists elementBytes pointerBytes hash hashWord word request.malloc request.query request.identity request.adding state countMatch allocation metadata
    cases answer with
    | none => exact ⟨[], .memoryError state result, [cost], .memoryError call⟩
    | some branch =>
      have raw := sourceSetStoredCallRun_project elementBytes hash hashWord request.malloc request.query request.identity call countMatch
      have nextMatch := sourceSetStoredCallRun_matches elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call countMatch allocation metadata
      have nextAllocation := sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord request.malloc request.query request.identity raw allocation
      have nextMetadata := sourceSetMutationCallRun_metadata_valid elementBytes pointerBytes hash hashWord request.malloc request.query request.identity raw allocation metadata
      obtain ⟨branches, outcome, costs, tail⟩ := ih result nextMatch nextAllocation nextMetadata
      exact ⟨branch :: branches, outcome, cost :: costs, .next call tail⟩

theorem sourceSetStoredCallsRun_birth_metadata (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetStoredOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetStoredCallsRun elementBytes hash hashWord requests sourceSetStoredBirth branches outcome costs) :
    (sourceSetStoredPrefix outcome).metadata = (pythonSetMetadataHistory branches).finalState := by
  have allocation : SourceSetArrayAllocationValid elementBytes (sourceSetArrayBirth (V := V)) :=
    ⟨by change 8 = 2 ^ 3; decide, fun _ => rfl, by intro impossible; cases impossible⟩
  have metadata : PythonSetMetadataValid (sourceSetProbeMetadata (sourceSetArrayBirth (V := V)).entries) := by
    change PythonSetMetadataValid (sourceSetProbeMetadata (List.replicate 8 (.empty : PythonSetProbeEntry V)))
    rw [sourceSetProbeMetadata_blank]
    exact ⟨by decide, by decide, by decide⟩
  have raw := sourceSetStoredCallsRun_project elementBytes pointerBytes hash hashWord run sourceSetStoredMatches_birth allocation metadata
  have agreement := (sourceSetStoredCallsRun_matches elementBytes pointerBytes hash hashWord run sourceSetStoredMatches_birth allocation metadata).1
  have computed := sourceSetCallsRun_birth_metadata elementBytes pointerBytes hash hashWord raw
  cases outcome <;> exact agreement.trans computed

theorem sourceSetStoredCallsRun_birth_capacity (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetStoredOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetStoredCallsRun elementBytes hash hashWord requests sourceSetStoredBirth branches outcome costs) :
    (sourceSetStoredReturned outcome).array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory branches).peakUsed := by
  have allocation : SourceSetArrayAllocationValid elementBytes (sourceSetArrayBirth (V := V)) :=
    ⟨by change 8 = 2 ^ 3; decide, fun _ => rfl, by intro impossible; cases impossible⟩
  have metadata : PythonSetMetadataValid (sourceSetProbeMetadata (sourceSetArrayBirth (V := V)).entries) := by
    change PythonSetMetadataValid (sourceSetProbeMetadata (List.replicate 8 (.empty : PythonSetProbeEntry V)))
    rw [sourceSetProbeMetadata_blank]
    exact ⟨by decide, by decide, by decide⟩
  have raw := sourceSetStoredCallsRun_project elementBytes pointerBytes hash hashWord run sourceSetStoredMatches_birth allocation metadata
  have bounded := sourceSetCallsRun_birth_capacity elementBytes pointerBytes hash hashWord raw
  cases outcome <;> exact bounded

theorem sourceSetStoredCallsRun_table_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (requests : V → List (SourceSetRequest V))
    (states : V → SourceSetStoredState V) (branches : V → List PythonSetMutationBranch) (costs : V → List SourceSetCallCost)
    (calls : ∀ node, SourceSetStoredCallsRun elementBytes hash hashWord (requests node) sourceSetStoredBirth
      (branches node) (.finished (states node)) (costs node)) :
    SourceSetHistoryRepresentation (fun node => (states node).array.entries.map sourceSetProbeSlot) branches := by
  intro node
  have stored := sourceSetStoredCallsRun_birth_metadata elementBytes pointerBytes hash hashWord (calls node)
  have allocation : SourceSetArrayAllocationValid elementBytes (sourceSetArrayBirth (V := V)) :=
    ⟨by change 8 = 2 ^ 3; decide, fun _ => rfl, by intro impossible; cases impossible⟩
  have metadata : PythonSetMetadataValid (sourceSetProbeMetadata (sourceSetArrayBirth (V := V)).entries) := by
    change PythonSetMetadataValid (sourceSetProbeMetadata (List.replicate 8 (.empty : PythonSetProbeEntry V)))
    rw [sourceSetProbeMetadata_blank]
    exact ⟨by decide, by decide, by decide⟩
  have matching := (sourceSetStoredCallsRun_matches elementBytes pointerBytes hash hashWord (calls node)
    sourceSetStoredMatches_birth allocation metadata).2
  have computed : sourceSetProbeMetadata (states node).array.entries = (pythonSetMetadataHistory (branches node)).finalState := matching.symm.trans stored
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.length_map, sourceSetProbeMetadata] using congrArg PythonSetMetadata.capacity computed
  · exact congrArg PythonSetMetadata.used computed
  · exact congrArg PythonSetMetadata.filled computed

theorem sourceSetStoredCallsRun_capacity_sum (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (requests : V → List (SourceSetRequest V))
    (states : V → SourceSetStoredState V) (branches : V → List PythonSetMutationBranch) (costs : V → List SourceSetCallCost)
    (calls : ∀ node, SourceSetStoredCallsRun elementBytes hash hashWord (requests node) sourceSetStoredBirth
      (branches node) (.finished (states node)) (costs node)) (vertices : List V) :
    vertexWeightSum (sourceSetCapacity (fun node => (states node).array.entries.map sourceSetProbeSlot)) vertices ≤
      sourceSetHistoricalCapacityBound vertices branches :=
  sourceSetHistoryRepresentation_sum vertices _ branches
    (sourceSetStoredCallsRun_table_history elementBytes pointerBytes hash hashWord requests states branches costs calls)

end LNF.Reducible
