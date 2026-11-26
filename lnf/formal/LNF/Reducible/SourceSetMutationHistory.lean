module

public import LNF.Reducible.SourceSetMutationCall

public section

/-! Actual add/discard request histories, including the last allocation
failure and its partial write. Full finite driver existence is constructed
from normal array/allocation metadata and primitive responses. Its successful
prefix projects to the computed metadata walk; the final match and peak-
capacity bound are DERIVED, not a history/output/cost certificate. Concrete
graph-object/ownership/type/hash/equality/refcount binding remains open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure SourceSetRequest (V : Type u) where
  adding : Bool
  query : V
  identity : Nat
  malloc : Nat → Option Nat

inductive SourceSetCallsOutcome (V : Type u) where
  | finished (state : SourceSetArrayState V)
  | memoryError (before after : SourceSetArrayState V)

@[expose] def sourceSetCallsPrefixState : SourceSetCallsOutcome V → SourceSetArrayState V
  | .finished state | .memoryError state _ => state

@[expose] def sourceSetCallsReturnedState : SourceSetCallsOutcome V → SourceSetArrayState V
  | .finished state | .memoryError _ state => state

def sourceSetCallsFailed : SourceSetCallsOutcome V → Bool
  | .finished _ => false
  | .memoryError _ _ => true

inductive SourceSetCallsRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) :
    List (SourceSetRequest V) → SourceSetArrayState V → List PythonSetMutationBranch → SourceSetCallsOutcome V → List SourceSetCallCost → Prop where
  | done (state : SourceSetArrayState V) : SourceSetCallsRun elementBytes hash hashWord [] state [] (.finished state) []
  | next {request : SourceSetRequest V} {rest : List (SourceSetRequest V)} {state nextState : SourceSetArrayState V}
      {branch : PythonSetMutationBranch} {cost : SourceSetCallCost} {branches : List PythonSetMutationBranch}
      {outcome : SourceSetCallsOutcome V} {costs : List SourceSetCallCost} :
      SourceSetMutationCallRun elementBytes hash hashWord request.malloc request.query request.identity request.adding state (some branch) nextState cost →
      SourceSetCallsRun elementBytes hash hashWord rest nextState branches outcome costs →
      SourceSetCallsRun elementBytes hash hashWord (request :: rest) state (branch :: branches) outcome (cost :: costs)
  | memoryError {request : SourceSetRequest V} {rest : List (SourceSetRequest V)} {state result : SourceSetArrayState V} {cost : SourceSetCallCost} :
      SourceSetMutationCallRun elementBytes hash hashWord request.malloc request.query request.identity request.adding state none result cost →
      SourceSetCallsRun elementBytes hash hashWord (request :: rest) state [] (.memoryError state result) [cost]

theorem sourceSetCallsRun_prefix_metadata (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {state : SourceSetArrayState V} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetCallsOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetCallsRun elementBytes hash hashWord requests state branches outcome costs) :
    SourceSetArrayAllocationValid elementBytes state → PythonSetMetadataValid (sourceSetProbeMetadata state.entries) →
    sourceSetProbeMetadata (sourceSetCallsPrefixState outcome).entries =
      (pythonSetMetadataWalk (sourceSetProbeMetadata state.entries) branches).finalState := by
  induction run with
  | done => intro _ _; rfl
  | memoryError call => intro _ _; rfl
  | @next request rest state nextState branch cost branches outcome costs call tail ih =>
    intro allocation metadata
    have nextAllocation := sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call allocation
    have nextMetadata := sourceSetMutationCallRun_metadata_valid elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call allocation metadata
    have step := sourceSetMutationCallRun_metadata elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call allocation metadata
    change _ = (pythonSetMetadataWalk (pythonSetMetadataStep (sourceSetProbeMetadata state.entries) branch) branches).finalState
    rw [← step]
    exact ih nextAllocation nextMetadata

theorem sourceSetCallsRun_prefix_allocation (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {state : SourceSetArrayState V} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetCallsOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetCallsRun elementBytes hash hashWord requests state branches outcome costs) :
    SourceSetArrayAllocationValid elementBytes state → SourceSetArrayAllocationValid elementBytes (sourceSetCallsPrefixState outcome) := by
  induction run with
  | done | memoryError call => exact id
  | @next request rest state nextState branch cost branches outcome costs call tail ih =>
    intro allocation
    exact ih (sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call allocation)

theorem sourceSetCallsRun_returned_length (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {state : SourceSetArrayState V} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetCallsOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetCallsRun elementBytes hash hashWord requests state branches outcome costs) :
    SourceSetArrayAllocationValid elementBytes state →
    (sourceSetCallsReturnedState outcome).entries.length = (sourceSetCallsPrefixState outcome).entries.length := by
  induction run with
  | done => intro _; rfl
  | @memoryError request rest state result cost call =>
    intro allocation
    exact (sourceSetMutationCallRun_error_write elementBytes hash hashWord request.malloc request.query request.identity call allocation.1).2.1
  | @next request rest state nextState branch cost branches outcome costs call tail ih =>
    intro allocation
    exact ih (sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call allocation)

theorem sourceSetCallsRun_cost_count (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {state : SourceSetArrayState V} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetCallsOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetCallsRun elementBytes hash hashWord requests state branches outcome costs) :
    costs.length = branches.length + if sourceSetCallsFailed outcome then 1 else 0 := by
  induction run with
  | done | memoryError call => rfl
  | next call tail ih => simp only [List.length_cons]; omega

theorem sourceSetCallsRun_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64)
    (requests : List (SourceSetRequest V)) (state : SourceSetArrayState V)
    (allocation : SourceSetArrayAllocationValid elementBytes state)
    (metadata : PythonSetMetadataValid (sourceSetProbeMetadata state.entries)) :
    ∃ branches outcome costs, SourceSetCallsRun elementBytes hash hashWord requests state branches outcome costs := by
  induction requests generalizing state with
  | nil => exact ⟨[], .finished state, [], .done state⟩
  | cons request rest ih =>
    obtain ⟨answer, result, cost, call⟩ := sourceSetMutationCallRun_exists elementBytes pointerBytes hash hashWord word request.malloc request.query request.identity request.adding state allocation metadata
    cases answer with
    | none => exact ⟨[], .memoryError state result, [cost], .memoryError call⟩
    | some branch =>
      have nextAllocation := sourceSetMutationCallRun_allocation elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call allocation
      have nextMetadata := sourceSetMutationCallRun_metadata_valid elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call allocation metadata
      obtain ⟨branches, outcome, costs, tail⟩ := ih result nextAllocation nextMetadata
      exact ⟨branch :: branches, outcome, cost :: costs, .next call tail⟩

theorem sourceSetCallsRun_birth_metadata (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetCallsOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetCallsRun elementBytes hash hashWord requests sourceSetArrayBirth branches outcome costs) :
    sourceSetProbeMetadata (sourceSetCallsPrefixState outcome).entries = (pythonSetMetadataHistory branches).finalState := by
  have allocation : SourceSetArrayAllocationValid elementBytes (sourceSetArrayBirth (V := V)) := by
    exact ⟨by change 8 = 2 ^ 3; decide, fun _ => rfl, by intro impossible; cases impossible⟩
  have metadata : PythonSetMetadataValid (sourceSetProbeMetadata (sourceSetArrayBirth (V := V)).entries) := by
    change PythonSetMetadataValid (sourceSetProbeMetadata (List.replicate 8 (.empty : PythonSetProbeEntry V)))
    rw [sourceSetProbeMetadata_blank]
    exact ⟨by decide, by decide, by decide⟩
  have matched := sourceSetCallsRun_prefix_metadata elementBytes pointerBytes hash hashWord run allocation metadata
  change _ = (pythonSetMetadataWalk ⟨8, 0, 0⟩ branches).finalState
  simpa only [sourceSetArrayBirth, sourceSetProbeMetadata_blank] using matched

theorem sourceSetCallsRun_birth_capacity (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat)
    {requests : List (SourceSetRequest V)} {branches : List PythonSetMutationBranch}
    {outcome : SourceSetCallsOutcome V} {costs : List SourceSetCallCost}
    (run : SourceSetCallsRun elementBytes hash hashWord requests sourceSetArrayBirth branches outcome costs) :
    (sourceSetCallsReturnedState outcome).entries.length ≤ 8 + 8 * (pythonSetMetadataHistory branches).peakUsed := by
  have allocation : SourceSetArrayAllocationValid elementBytes (sourceSetArrayBirth (V := V)) :=
    ⟨by change 8 = 2 ^ 3; decide, fun _ => rfl, by intro impossible; cases impossible⟩
  rw [sourceSetCallsRun_returned_length elementBytes pointerBytes hash hashWord run allocation]
  have matched := congrArg PythonSetMetadata.capacity (sourceSetCallsRun_birth_metadata elementBytes pointerBytes hash hashWord run)
  change (sourceSetCallsPrefixState outcome).entries.length = _ at matched
  rw [matched]
  exact pythonSetMetadataHistory_capacity branches

end LNF.Reducible
