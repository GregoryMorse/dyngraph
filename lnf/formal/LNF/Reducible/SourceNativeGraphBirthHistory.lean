module

public import LNF.Reducible.SourceNativeSetRegistryBirth
public import LNF.Reducible.SourceNativeGraphCallHistory

public section

/-! Successful primitive object payload allocation and literal reset bind a
native registry birth to the graph dictionary/object birth. Finite allocation
responses construct the executed birth prefix; None stops before reset or the
next allocation. Native type/refcount/GC and dictionary exceptions are separate
interfaces, not inferred from these client effects. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure NativeGraphClientReady (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) : Prop where
  allocations : NativeWordAllocationsValid registry.allocations
  heap : NativeWordHeapValid registry.heap
  scratchOwned : NativeWordOwns registry.allocations (nativeSetTableBuffer scratch 8)
  receivers : NativeSetRegistryReady dummy objectValue scratch registry
  graphValid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph
  graphReady : SourceGraphSetStateReady graph
  binding : NativeGraphSetBinding registry graph

omit [DecidableEq V] in
theorem nativeGraphSetBirth_fresh (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (registry : NativeSetRegistry V)
    (graph : SourceGraphSetState V) (ready : NativeSetRegistryReady dummy objectValue scratch registry)
    (binding : NativeGraphSetBinding registry graph) (object : Nat) (fresh : NativeSetObjectFresh registry.allocations object) :
    graph.store object = none := by
  have absent := nativeSetRegistryFresh_absent dummy objectValue scratch registry ready object fresh
  cases found : graph.store object with
  | none => rfl
  | some record =>
    obtain ⟨table, represented⟩ := binding object record found
    rw [absent] at represented
    cases represented

theorem nativeGraphSetBinding_birth (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
    (binding : NativeGraphSetBinding registry graph) (role : Bool) (node : V) (object : Nat) :
    NativeGraphSetBinding (nativeSetRegistryBirth registry object) (sourceGraphSetBirth graph role node object) := by
  intro other record found
  change sourceSetObjectWrite graph.store object sourceSetObjectBirth other = some record at found
  by_cases selected : other = object
  · subst other
    rw [sourceSetObjectWrite_self] at found
    cases found
    exact ⟨object + 64, nativeSetRegistryBirth_self registry object⟩
  · rw [sourceSetObjectWrite_other _ _ _ _ selected] at found
    obtain ⟨table, present⟩ := binding other record found
    exact ⟨table, (nativeSetRegistryBirth_other registry object other selected).trans present⟩

theorem nativeGraphSetBirth_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (role : Bool) (node : V)
    (object : Nat) (fresh : NativeSetObjectFresh registry.allocations object) :
    NativeGraphClientReady dummy objectValue scratch hash (nativeSetRegistryBirth registry object) (sourceGraphSetBirth graph role node object) ∧
      SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue (.birth role node object) graph (sourceGraphSetBirth graph role node object) false := by
  have sourceFresh := nativeGraphSetBirth_fresh dummy objectValue scratch registry graph ready.receivers ready.binding object fresh
  have step : SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue (.birth role node object) graph (sourceGraphSetBirth graph role node object) false :=
    .birth graph role node object sourceFresh
  have receivers := nativeSetRegistryBirth_ready dummy objectValue scratch registry ready.allocations ready.heap ready.receivers ready.scratchOwned object fresh
  have newborn := receivers.fields object (object + 64) sourceSetStoredBirth (nativeSetRegistryBirth_self registry object)
  exact ⟨⟨newborn.allocationsValid, newborn.heapValid, newborn.ranges.2.1, receivers,
    sourceGraphSetStep_valid 16 (by omega) hash nativeSetHashWord64 objectValue step ready.graphValid,
    sourceGraphSetStep_ready 16 hash nativeSetHashWord64 objectValue step rfl ready.graphReady,
    nativeGraphSetBinding_birth registry graph ready.binding role node object⟩, step⟩

structure NativeGraphObjectBirthRequest (V : Type u) where
  role : Bool
  node : V
  malloc : NativeSetRegistry V → Option Nat

@[expose] def NativeGraphObjectMallocProvenance (request : NativeGraphObjectBirthRequest V) : Prop :=
  ∀ registry, NativeWordAllocationsValid registry.allocations →
    ∀ object, request.malloc registry = some object → NativeSetObjectFresh registry.allocations object

inductive NativeGraphObjectBirthRun : List (NativeGraphObjectBirthRequest V) → NativeSetRegistry V → SourceGraphSetState V →
    List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V → Bool → Prop where
  | done (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) : NativeGraphObjectBirthRun [] registry graph [] registry graph false
  | next {request : NativeGraphObjectBirthRequest V} {rest : List (NativeGraphObjectBirthRequest V)}
      {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {object : Nat}
      {events : List (SourceGraphSetEvent V)} {failed : Bool} :
      request.malloc registry = some object → NativeSetObjectFresh registry.allocations object →
      NativeGraphObjectBirthRun rest (nativeSetRegistryBirth registry object) (sourceGraphSetBirth graph request.role request.node object) events after result failed →
      NativeGraphObjectBirthRun (request :: rest) registry graph (.birth request.role request.node object :: events) after result failed
  | error {request : NativeGraphObjectBirthRequest V} {rest : List (NativeGraphObjectBirthRequest V)}
      {registry : NativeSetRegistry V} {graph : SourceGraphSetState V} :
      request.malloc registry = none → NativeGraphObjectBirthRun (request :: rest) registry graph [] registry graph true

theorem nativeGraphObjectBirthRun_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (requests : List (NativeGraphObjectBirthRequest V)) (valid : ∀ request, request ∈ requests → NativeGraphObjectMallocProvenance request)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    ∃ events after result failed, NativeGraphObjectBirthRun requests registry graph events after result failed := by
  induction requests generalizing registry graph with
  | nil => exact ⟨[], registry, graph, false, .done registry graph⟩
  | cons request rest ih =>
    cases response : request.malloc registry with
    | none => exact ⟨[], registry, graph, true, .error response⟩
    | some object =>
      have fresh := valid request List.mem_cons_self registry ready.allocations object response
      have afterReady := (nativeGraphSetBirth_ready dummy objectValue scratch hash registry graph ready request.role request.node object fresh).1
      obtain ⟨events, after, result, failed, tail⟩ := ih (fun request member => valid request (List.mem_cons_of_mem _ member)) _ _ afterReady
      exact ⟨.birth request.role request.node object :: events, after, result, failed, .next response fresh tail⟩

theorem nativeGraphObjectBirthRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    {requests : List (NativeGraphObjectBirthRequest V)} {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V}
    {events : List (SourceGraphSetEvent V)} {failed : Bool} (run : NativeGraphObjectBirthRun requests registry graph events after result failed) :
    NativeGraphClientReady dummy objectValue scratch hash registry graph →
      NativeGraphClientReady dummy objectValue scratch hash after result ∧ SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events graph result false := by
  induction run with
  | done => intro ready; exact ⟨ready, .done _⟩
  | error response => intro ready; exact ⟨ready, .done _⟩
  | @next request rest registry after graph result object events failed response fresh tail ih =>
    intro ready
    obtain ⟨nextReady, step⟩ := nativeGraphSetBirth_ready dummy objectValue scratch hash registry graph ready request.role request.node object fresh
    obtain ⟨finalReady, source⟩ := ih nextReady
    exact ⟨finalReady, .next step source⟩

theorem nativeGraphObjectBirthRun_counts {requests : List (NativeGraphObjectBirthRequest V)} {registry after : NativeSetRegistry V}
    {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun requests registry graph events after result failed) :
    events.length + (if failed then 1 else 0) ≤ requests.length ∧ (failed = false → events.length = requests.length) := by
  induction run with
  | done => exact ⟨by simp, fun _ => rfl⟩
  | error response => exact ⟨by change 1 ≤ _ + 1; omega, by intro impossible; cases impossible⟩
  | next response fresh tail ih => simp only [List.length_cons]; exact ⟨by omega, fun ok => by have same := ih.2 ok; omega⟩

theorem nativeGraphObjectBirthRun_owned_frame {requests : List (NativeGraphObjectBirthRequest V)} {registry after : NativeSetRegistry V}
    {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun requests registry graph events after result failed) (view : NativeWordBuffer) :
    NativeWordOwns registry.allocations view → NativeWordOwns after.allocations view ∧
      ∀ address, NativeWordMember view address → after.heap address = registry.heap address := by
  induction run with
  | done | error response => intro owned; exact ⟨owned, fun _ _ => rfl⟩
  | @next request rest registry after graph result object events failed response fresh tail ih =>
    intro owned
    have first := nativeSetRegistryBirth_owned_frame registry object fresh view owned
    obtain ⟨finalOwns, finalFrame⟩ := ih first.1
    exact ⟨finalOwns, fun address member => (finalFrame address member).trans (first.2 address member)⟩

@[expose] def nativeGraphBirthReference (event : SourceGraphSetEvent V) : Bool × V :=
  match event with
  | .birth role node _ | .call role node _ => (role, node)

theorem nativeGraphObjectBirthRun_order {requests : List (NativeGraphObjectBirthRequest V)} {registry after : NativeSetRegistry V}
    {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun requests registry graph events after result failed) :
    events.map nativeGraphBirthReference = (requests.take events.length).map (fun request => (request.role, request.node)) := by
  induction run with
  | done | error response => rfl
  | next response fresh tail ih => simpa only [List.map_cons, List.length_cons, List.take_succ_cons, nativeGraphBirthReference] using congrArg (List.cons _) ih

theorem nativeGraphObjectBirthRun_keeps_reference {requests : List (NativeGraphObjectBirthRequest V)} {registry after : NativeSetRegistry V}
    {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun requests registry graph events after result failed) (role : Bool) (node : V) :
    (graph.refs role node).isSome = true → (result.refs role node).isSome = true := by
  induction run with
  | done | error response => exact id
  | @next request rest registry after graph result object events failed response fresh tail ih =>
    intro present
    apply ih
    by_cases selected : role = request.role ∧ node = request.node
    · simp [sourceGraphSetBirth, selected]
    · simpa only [sourceGraphSetBirth, ite_eq_right selected] using present

theorem nativeGraphObjectBirthRun_registered {requests : List (NativeGraphObjectBirthRequest V)} {registry after : NativeSetRegistry V}
    {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun requests registry graph events after result failed) :
    failed = false → ∀ request, request ∈ requests → (result.refs request.role request.node).isSome = true := by
  induction run with
  | done => intro ok request member; cases member
  | error response => intro impossible; cases impossible
  | @next request rest registry after graph result object events failed response fresh tail ih =>
    intro ok observed member
    rcases List.mem_cons.mp member with rfl | later
    · apply nativeGraphObjectBirthRun_keeps_reference tail observed.role observed.node
      simp [sourceGraphSetBirth]
    · exact ih ok observed later

end LNF.Reducible
