module

public import LNF.Reducible.SourceNativeGraphSetCall

public section

/-! Ordered graph calls construct their source events from the current shared
native receiver. The same native result updates the dictionary object record.
An allocation failure or remove-missing method error stops the caller before
the next request. This is the aligned-word client/API interface, not a native
dictionary, object-constructor, refcount or byte implementation theorem. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeGraphCallRequest (V : Type u) where
  role : Bool
  node : V
  request : NativeSetReceiverRequest V

inductive NativeGraphCallStep (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) :
    NativeGraphCallRequest V → NativeSetRegistry V → SourceGraphSetState V →
      NativeSetRegistry V → SourceGraphSetState V → SourceGraphSetEvent V → Bool → SourceSetCallCost → Prop where
  | call (request : NativeGraphCallRequest V) (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
      (object table : Nat) (record : SourceSetObjectRecord V) (before : SourceSetStoredState V)
      (branch : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult V) (cost : SourceSetCallCost) :
      graph.refs request.role request.node = some object → graph.store object = some record → record.outcome = .finished before →
      registry.records object = some (table, before) →
      NativeSetRegistryCall dummy objectValue scratch hash object request.request registry branch result cost →
      SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue
        (.call request.role request.node (nativeGraphSourceRequest request.request (nativeSetRegistryReceiver registry table before))) graph
        (sourceGraphSetWrite graph object (sourceSetObjectCallRecord record (nativeGraphSourceRequest request.request (nativeSetRegistryReceiver registry table before)) before result.state branch cost))
        (sourceSetMethodFailed request.request.adding branch) →
      NativeGraphCallStep dummy objectValue scratch hash request registry graph (nativeSetRegistryWrite registry object result)
        (sourceGraphSetWrite graph object (sourceSetObjectCallRecord record (nativeGraphSourceRequest request.request (nativeSetRegistryReceiver registry table before)) before result.state branch cost))
        (.call request.role request.node (nativeGraphSourceRequest request.request (nativeSetRegistryReceiver registry table before)))
        (sourceSetMethodFailed request.request.adding branch) cost

theorem nativeGraphCallStep_preserves (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {request : NativeGraphCallRequest V} {registry after : NativeSetRegistry V} {graph next : SourceGraphSetState V}
    {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash request registry graph after next event failed cost)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (binding : NativeGraphSetBinding registry graph) :
    NativeGraphSetBinding after next ∧ NativeSetRegistrySeparated scratch after ∧
      (failed = false → NativeSetRegistryReady dummy objectValue scratch after) ∧
      SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue event graph next failed ∧ next.refs = graph.refs := by
  cases step with
  | call object table record before branch result cost reference found completed present call source =>
    have preserved := nativeSetRegistryCall_preserves dummy objectValue scratch hash object request.request registry call ready
    refine ⟨nativeGraphSetBinding_write registry graph binding object record _ before branch result cost, preserved.1, ?_, source, rfl⟩
    intro ok
    cases branch with
    | none => cases ok
    | some tag => exact preserved.2.1 tag rfl

theorem nativeGraphCallStep_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (request : NativeGraphCallRequest V)
    (valid : NativeSetReceiverRequestValid dummy objectValue hash request.request)
    (registry : NativeSetRegistry V) (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (graph : SourceGraphSetState V) (live : SourceGraphSetRefsLive graph) (graphReady : SourceGraphSetStateReady graph)
    (binding : NativeGraphSetBinding registry graph) (registered : ∃ object, graph.refs request.role request.node = some object) :
    ∃ after next event failed cost, NativeGraphCallStep dummy objectValue scratch hash request registry graph after next event failed cost := by
  obtain ⟨object, reference⟩ := registered
  obtain ⟨record, found⟩ := live request.role request.node object reference
  obtain ⟨before, completed⟩ := graphReady object record found
  obtain ⟨table, branch, result, cost, present, call, source, rest⟩ := nativeGraphSetCall_exists dummy dummyPositive dummyBound objectValue scratch hash
    registry ready graph binding request.role request.node object reference record found before completed request.request valid
  exact ⟨_, _, _, _, cost, .call request registry graph object table record before branch result cost reference found completed present call source⟩

inductive NativeGraphCallRun (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) :
    List (NativeGraphCallRequest V) → NativeSetRegistry V → SourceGraphSetState V → List (SourceGraphSetEvent V) →
      NativeSetRegistry V → SourceGraphSetState V → Bool → List SourceSetCallCost → Prop where
  | done (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) :
      NativeGraphCallRun dummy objectValue scratch hash [] registry graph [] registry graph false []
  | next {request : NativeGraphCallRequest V} {rest : List (NativeGraphCallRequest V)}
      {registry middle after : NativeSetRegistry V} {graph next result : SourceGraphSetState V}
      {event : SourceGraphSetEvent V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {cost : SourceSetCallCost} {costs : List SourceSetCallCost} :
      NativeGraphCallStep dummy objectValue scratch hash request registry graph middle next event false cost →
      NativeGraphCallRun dummy objectValue scratch hash rest middle next events after result failed costs →
      NativeGraphCallRun dummy objectValue scratch hash (request :: rest) registry graph (event :: events) after result failed (cost :: costs)
  | error {request : NativeGraphCallRequest V} {rest : List (NativeGraphCallRequest V)}
      {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {cost : SourceSetCallCost} :
      NativeGraphCallStep dummy objectValue scratch hash request registry graph after result event true cost →
      NativeGraphCallRun dummy objectValue scratch hash (request :: rest) registry graph [event] after result true [cost]

theorem nativeGraphCallRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (requests : List (NativeGraphCallRequest V))
    (valid : ∀ request, request ∈ requests → NativeSetReceiverRequestValid dummy objectValue hash request.request)
    (registry : NativeSetRegistry V) (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (graph : SourceGraphSetState V) (graphValid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph)
    (graphReady : SourceGraphSetStateReady graph) (binding : NativeGraphSetBinding registry graph)
    (registered : ∀ request, request ∈ requests → ∃ object, graph.refs request.role request.node = some object) :
    ∃ events after result failed costs, NativeGraphCallRun dummy objectValue scratch hash requests registry graph events after result failed costs := by
  induction requests generalizing registry graph with
  | nil => exact ⟨[], registry, graph, false, [], .done registry graph⟩
  | cons request rest ih =>
    obtain ⟨middle, next, event, failed, cost, step⟩ := nativeGraphCallStep_exists dummy dummyPositive dummyBound objectValue scratch hash request
      (valid request List.mem_cons_self) registry ready graph graphValid.2.1 graphReady binding (registered request List.mem_cons_self)
    cases failed with
    | true => exact ⟨[event], middle, next, true, [cost], .error step⟩
    | false =>
      obtain ⟨nextBinding, separated, nextReady, source, refs⟩ := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready binding
      have remaining : ∀ request, request ∈ rest → ∃ object, next.refs request.role request.node = some object := by
        intro request member
        rw [refs]
        exact registered request (List.mem_cons_of_mem _ member)
      obtain ⟨events, after, result, failed, costs, tail⟩ := ih (fun request member => valid request (List.mem_cons_of_mem _ member)) middle (nextReady rfl) next
        (sourceGraphSetStep_valid 16 (by omega) hash nativeSetHashWord64 objectValue source graphValid)
        (sourceGraphSetStep_ready 16 hash nativeSetHashWord64 objectValue source rfl graphReady) nextBinding remaining
      exact ⟨event :: events, after, result, failed, cost :: costs, .next step tail⟩

theorem nativeGraphCallRun_projection (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeGraphCallRequest V)} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {costs : List SourceSetCallCost}
    (run : NativeGraphCallRun dummy objectValue scratch hash requests registry graph events after result failed costs) :
    NativeSetRegistryReady dummy objectValue scratch registry → NativeGraphSetBinding registry graph →
      NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result failed := by
  induction run with
  | done => intro ready binding; exact ⟨binding, ready.separated, .done _⟩
  | error step =>
    intro ready binding
    obtain ⟨nextBinding, separated, nextReady, source, refs⟩ := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready binding
    exact ⟨nextBinding, separated, .error source⟩
  | next step tail ih =>
    intro ready binding
    obtain ⟨nextBinding, separated, nextReady, source, refs⟩ := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready binding
    obtain ⟨finalBinding, finalSeparated, rest⟩ := ih (nextReady rfl) nextBinding
    exact ⟨finalBinding, finalSeparated, .next source rest⟩

theorem nativeGraphCallRun_counts (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeGraphCallRequest V)} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {costs : List SourceSetCallCost}
    (run : NativeGraphCallRun dummy objectValue scratch hash requests registry graph events after result failed costs) :
    events.length = costs.length ∧ costs.length ≤ requests.length := by
  induction run with
  | done => exact ⟨rfl, Nat.zero_le _⟩
  | error step => exact ⟨rfl, by change 1 ≤ _ + 1; omega⟩
  | next step tail ih => simp only [List.length_cons]; exact ⟨by omega, by omega⟩

theorem nativeGraphCallRun_normal_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeGraphCallRequest V)} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} {costs : List SourceSetCallCost}
    (run : NativeGraphCallRun dummy objectValue scratch hash requests registry graph events after result failed costs) :
    failed = false → NativeSetRegistryReady dummy objectValue scratch registry → NativeGraphSetBinding registry graph →
      SourceGraphSetStateReady graph → NativeSetRegistryReady dummy objectValue scratch after ∧ SourceGraphSetStateReady result := by
  induction run with
  | done => intro ok ready binding graphReady; exact ⟨ready, graphReady⟩
  | error step => intro impossible; cases impossible
  | next step tail ih =>
    intro ok ready binding graphReady
    obtain ⟨nextBinding, separated, nextReady, source, refs⟩ := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready binding
    exact ih ok (nextReady rfl) nextBinding (sourceGraphSetStep_ready 16 hash nativeSetHashWord64 objectValue source rfl graphReady)

def nativeGraphEdgeRequests (adding : Bool) (a b : V) (bIdentity aIdentity : Nat)
    (succMalloc predMalloc : NativeSetReceiverState V → Nat → Option Nat) : List (NativeGraphCallRequest V) :=
  [⟨true, a, ⟨adding, b, bIdentity, succMalloc⟩⟩, ⟨false, b, ⟨adding, a, aIdentity, predMalloc⟩⟩]

theorem nativeGraphEdgeRequests_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (graph : SourceGraphSetState V)
    (graphValid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph)
    (graphReady : SourceGraphSetStateReady graph) (binding : NativeGraphSetBinding registry graph)
    (adding : Bool) (a b : V) (bIdentity aIdentity : Nat) (succMalloc predMalloc : NativeSetReceiverState V → Nat → Option Nat)
    (succValid : NativeSetReceiverRequestValid dummy objectValue hash ⟨adding, b, bIdentity, succMalloc⟩)
    (predValid : NativeSetReceiverRequestValid dummy objectValue hash ⟨adding, a, aIdentity, predMalloc⟩)
    (succFound : ∃ object, graph.refs true a = some object) (predFound : ∃ object, graph.refs false b = some object) :
    ∃ events after result failed costs,
      NativeGraphCallRun dummy objectValue scratch hash (nativeGraphEdgeRequests adding a b bIdentity aIdentity succMalloc predMalloc)
        registry graph events after result failed costs := by
  apply nativeGraphCallRun_exists dummy dummyPositive dummyBound objectValue scratch hash _ _ registry ready graph graphValid graphReady binding
  · intro request member
    simp only [nativeGraphEdgeRequests, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact succFound
    · exact predFound
  · intro request member
    simp only [nativeGraphEdgeRequests, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact succValid
    · exact predValid

end LNF.Reducible
