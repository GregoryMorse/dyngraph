module

public import LNF.Reducible.SourceNativeGraphIteratorReleasedNested
import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! SAME created outer runs derive transpose membership and all-outcome
capacity/API/primitive charges. Counts are source client events, not machine
loads or constant-time allocator/hash/library bounds. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphIteratorReleasedNestedRun_inspected (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc vertices registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph →
      slots ≤ vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) vertices := by
  induction run with
  | done => intro ready; exact Nat.zero_le _
  | @error source rest registry after graph result object table state answer fields events slots reads costs releaseEvents reference present actual row =>
    intro ready
    have first := (nativeGraphIteratorReleasedRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ _ row).2.2.1
    have size : state.array.entries.length = (sourceGraphOutgoingTables graph source).length := by rw [actual, List.length_map]
    change slots ≤ (sourceGraphOutgoingTables graph source).length + vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) rest
    omega
  | @next source rest registry middle after graph nextGraph result object table state answer fields rowEvents events failed rowSlots slots attempts dictionaryCalls rowReads reads rowCosts costs rowReleaseEvents releaseEvents reference present actual row tail ih =>
    intro ready
    have first := (nativeGraphIteratorReleasedRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ _ row).2.2.1
    have post := nativeGraphIteratorReleasedRowRun_post dummy dummyPositive objectValue scratch hash _ _ _ _ _ _ _ row ready reference present
    have remaining := ih (post.2.2.1 rfl)
    have frames := nativeGraphIteratorReleasedRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ _ row ready.graphValid
    have tables : ∀ node, sourceGraphOutgoingTables nextGraph node = sourceGraphOutgoingTables graph node := by
      intro node
      unfold sourceGraphOutgoingTables
      rw [frames node]
    have weight : vertexWeightSum (fun node => (sourceGraphOutgoingTables nextGraph node).length) rest =
        vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) rest := by
      apply congrArg (fun weight => vertexWeightSum weight rest)
      funext node
      exact congrArg List.length (tables node)
    rw [weight] at remaining
    have size : state.array.entries.length = (sourceGraphOutgoingTables graph source).length := by rw [actual, List.length_map]
    change rowSlots + slots ≤ (sourceGraphOutgoingTables graph source).length + vertexWeightSum (fun node => (sourceGraphOutgoingTables graph node).length) rest
    omega

theorem nativeGraphIteratorReleasedNestedRun_calls_bound (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc vertices registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph → reads.length ≤ (sourceGraphSuccEdges vertices graph).length + vertices.length := by
  induction run with
  | done => intro ready; exact Nat.zero_le _
  | @error source rest registry after graph result object table state answer fields events slots reads costs releaseEvents reference present actual row =>
    intro ready
    have first := (nativeGraphIteratorReleasedRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ _ row).2.1
    have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by rw [← actual, sourceGraphOutgoingTables_keys]
    rw [keys] at first
    simp only [sourceGraphSuccEdges, List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
    omega
  | @next source rest registry middle after graph nextGraph result object table state answer fields rowEvents events failed rowSlots slots attempts dictionaryCalls rowReads reads rowCosts costs rowReleaseEvents releaseEvents reference present actual row tail ih =>
    intro ready
    have first := (nativeGraphIteratorReleasedRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ _ row).2.1
    have keys : pythonSetKeys (state.array.entries.map sourceSetProbeSlot) = sourceGraphSetKeys graph true source := by rw [← actual, sourceGraphOutgoingTables_keys]
    rw [keys] at first
    have post := nativeGraphIteratorReleasedRowRun_post dummy dummyPositive objectValue scratch hash _ _ _ _ _ _ _ row ready reference present
    have remaining := ih (post.2.2.1 rfl)
    have frames := nativeGraphIteratorReleasedRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ _ row ready.graphValid
    rw [sourceGraphSuccEdges_frame rest graph nextGraph frames] at remaining
    simp only [List.length_append, sourceGraphSuccEdges, List.flatMap_cons, List.length_map, List.length_cons] at remaining ⊢
    omega

theorem nativeGraphIteratorReleasedNestedRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc vertices registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls) :
    events.length = costs.length ∧ attempts ≤ vertices.length ∧ dictionaryCalls = attempts + (if failed then 0 else 1) ∧
      (reads.map List.length).sum ≤ 2 * slots + 10 * reads.length ∧ releaseEvents.length ≤ attempts := by
  induction run with
  | done => simp
  | error reference present actual row =>
    have first := nativeGraphIteratorReleasedRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ _ row
    exact ⟨first.1, by simp, rfl, first.2.2.2.1, first.2.2.2.2⟩
  | next reference present actual row tail ih =>
    have first := nativeGraphIteratorReleasedRowRun_counts dummy objectValue scratch hash _ _ _ _ _ _ _ row
    simp only [List.length_append, List.length_cons, List.map_append, List.sum_append]
    exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem nativeGraphIteratorReleasedNestedRun_membership (dummy : Nat) (dummyPositive : 0 < dummy) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) (iteratorMalloc : V → NativeSetRegistry V → Option Nat)
    {vertices : List V} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)}
    {failed : Bool} {slots : Nat} {reads : List (List NativeOwnedMemoryEvent)} {costs : List SourceSetCallCost} {releaseEvents : List NativeOwnedMemoryEvent} {attempts dictionaryCalls : Nat}
    (run : NativeGraphIteratorReleasedNestedRun dummy objectValue scratch hash identity malloc iteratorMalloc vertices registry graph events after result failed slots reads costs releaseEvents attempts dictionaryCalls) :
    failed = false → NativeGraphClientReady dummy objectValue scratch hash registry graph → ∀ node key,
      key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨ (key, node) ∈ sourceGraphSuccEdges vertices graph := by
  induction run with
  | done => intro ok ready node key; simp [sourceGraphSuccEdges]
  | error => intro impossible; cases impossible
  | @next source rest registry middle after graph nextGraph result object table state answer fields rowEvents events failed rowSlots slots attempts dictionaryCalls rowReads reads rowCosts costs rowReleaseEvents releaseEvents reference present actual row tail ih =>
    intro ok ready node key
    have post := nativeGraphIteratorReleasedRowRun_post dummy dummyPositive objectValue scratch hash _ _ _ _ _ _ _ row ready reference present
    have later := ih ok (post.2.2.1 rfl) node key
    have frames := nativeGraphIteratorReleasedRowRun_outgoing dummy objectValue scratch hash _ _ _ _ _ _ _ row ready.graphValid
    rw [sourceGraphSuccEdges_frame rest graph nextGraph frames] at later
    have first := nativeGraphIteratorReleasedRowRun_membership dummy objectValue scratch hash _ _ _ _ _ _ _ row rfl ready.graphValid actual node key
    rw [later, first]
    simp only [sourceGraphSuccEdges, List.flatMap_cons, List.mem_append, or_assoc]

end LNF.Reducible
