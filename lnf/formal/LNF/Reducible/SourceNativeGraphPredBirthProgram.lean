module

public import LNF.Reducible.SourceNativeGraphBirthHistory
public import LNF.Reducible.SourceGraphPredBirthProgram

public section

/-! Bind pred = {x: set() for x in succ} to the SAME native payload births,
then construct its pred[y].add(x) calls from the resulting live registry.
Allocation failure keeps exactly the successful birth prefix and starts no
add. Dictionary enumeration/assignment and object allocator protocol remain
explicit interfaces; native dictionary/type/refcount/GC costs stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def nativeGraphPredBirthRequests (vertices : List V) (malloc : V → NativeSetRegistry V → Option Nat) : List (NativeGraphObjectBirthRequest V) :=
  vertices.map fun node => ⟨false, node, malloc node⟩

theorem nativeGraphPredDictionaryInit_ready (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    NativeGraphClientReady dummy objectValue scratch hash registry (sourceGraphPredDictionaryInit graph) :=
  ⟨ready.allocations, ready.heap, ready.scratchOwned, ready.receivers,
    sourceGraphPredDictionaryInit_valid 16 hash nativeSetHashWord64 objectValue graph ready.graphValid,
    sourceGraphPredDictionaryInit_ready graph ready.graphReady, ready.binding⟩

theorem nativeGraphPredBirthRun_exists (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (malloc : V → NativeSetRegistry V → Option Nat)
    (valid : ∀ node, node ∈ vertices → NativeGraphObjectMallocProvenance ⟨false, node, malloc node⟩)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    ∃ events after result failed, NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices malloc) registry (sourceGraphPredDictionaryInit graph) events after result failed := by
  apply nativeGraphObjectBirthRun_exists dummy objectValue scratch hash _ _ registry _ (nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready)
  intro request member
  obtain ⟨node, included, rfl⟩ := List.mem_map.mp member
  exact valid node included

theorem nativeGraphPredBirthRun_frames (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (malloc : V → NativeSetRegistry V → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices malloc) registry graph events after result failed)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    (∀ node, sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node) ∧
      ((∀ node, sourceGraphSetKeys graph false node = []) → ∀ node, sourceGraphSetKeys result false node = []) := by
  induction vertices generalizing registry graph result events with
  | nil => cases run with | done => exact ⟨fun _ => rfl, id⟩
  | cons node rest ih =>
    cases run with
    | error response => exact ⟨fun _ => rfl, id⟩
    | next response fresh tail =>
      rename_i object tailEvents
      have bornReady := (nativeGraphSetBirth_ready dummy objectValue scratch hash registry graph ready false node object fresh).1
      have sourceFresh := nativeGraphSetBirth_fresh dummy objectValue scratch registry graph ready.receivers ready.binding object fresh
      obtain ⟨frames, empty⟩ := ih tail bornReady
      refine ⟨?_, ?_⟩
      · intro query
        rw [frames query, sourceGraphSetBirth_observed graph false true node query object ready.graphValid.2.1 sourceFresh]
        simp
      · intro initiallyEmpty
        apply empty
        intro query
        rw [← sourceGraphSetObservedRecord_keys, sourceGraphSetBirth_observed graph false false node query object ready.graphValid.2.1 sourceFresh]
        by_cases selected : query = node
        · simp [selected, sourceSetObjectBirth, sourceSetStoredReturned, sourceSetStoredBirth, sourceSetArrayBirth,
            sourceSetProbeKeys, sourceSetProbeSlot, pythonSetKeys, pythonSetSlotKey]
        · simp only [eq_self, true_and, ite_eq_right selected]
          rw [sourceGraphSetObservedRecord_keys]
          exact initiallyEmpty query

theorem nativeGraphPredBirthRun_registered (vertices : List V) (malloc : V → NativeSetRegistry V → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices malloc) registry graph events after result failed) (ok : failed = false)
    (node : V) (member : node ∈ vertices) : ∃ object, result.refs false node = some object := by
  have present := nativeGraphObjectBirthRun_registered run ok ⟨false, node, malloc node⟩ (List.mem_map.mpr ⟨node, member, rfl⟩)
  cases found : result.refs false node with
  | none => rw [found] at present; cases present
  | some object => exact ⟨object, rfl⟩

theorem nativeGraphPredBirthRun_order (vertices : List V) (malloc : V → NativeSetRegistry V → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool}
    (run : NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices malloc) registry graph events after result failed) :
    events.map nativeGraphBirthReference = (vertices.take events.length).map (fun node => (false, node)) := by
  simpa only [nativeGraphPredBirthRequests, List.map_take, List.map_map, Function.comp_def] using nativeGraphObjectBirthRun_order run

@[expose] def nativeGraphPredCallRequests (edges : List (V × V)) (identity : V → Nat)
    (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat) : List (NativeGraphCallRequest V) :=
  edges.map fun edge => ⟨false, edge.2, ⟨true, edge.1, identity edge.1, malloc edge.1 edge.2⟩⟩

inductive NativeGraphPredConstructorRun (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat)
    (identity : V → Nat) (callMalloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) :
    NativeSetRegistry V → SourceGraphSetState V → List (SourceGraphSetEvent V) → NativeSetRegistry V → SourceGraphSetState V → Bool → List SourceSetCallCost → Prop where
  | birthError {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} :
      NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices birthMalloc) registry (sourceGraphPredDictionaryInit graph) events after result true →
      NativeGraphPredConstructorRun vertices birthMalloc identity callMalloc dummy objectValue scratch hash registry graph events after result true []
  | calls {registry born after : NativeSetRegistry V} {graph middle result : SourceGraphSetState V}
      {birthEvents callEvents : List (SourceGraphSetEvent V)} {failed : Bool} {costs : List SourceSetCallCost} :
      NativeGraphObjectBirthRun (nativeGraphPredBirthRequests vertices birthMalloc) registry (sourceGraphPredDictionaryInit graph) birthEvents born middle false →
      NativeGraphCallRun dummy objectValue scratch hash (nativeGraphPredCallRequests (sourceGraphSuccEdges vertices graph) identity callMalloc)
        born middle callEvents after result failed costs →
      NativeGraphPredConstructorRun vertices birthMalloc identity callMalloc dummy objectValue scratch hash registry graph (birthEvents ++ callEvents) after result failed costs

theorem nativeGraphPredConstructorRun_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64)
    (objectValue : Nat → V) (scratch : Nat) (hash : V → Int) (vertices : List V)
    (birthMalloc : V → NativeSetRegistry V → Option Nat)
    (birthValid : ∀ node, node ∈ vertices → NativeGraphObjectMallocProvenance ⟨false, node, birthMalloc node⟩)
    (identity : V → Nat) (callMalloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph)
    (endpoints : ∀ edge, edge ∈ sourceGraphSuccEdges vertices graph → edge.2 ∈ vertices)
    (callsValid : ∀ edge, edge ∈ sourceGraphSuccEdges vertices graph →
      NativeSetReceiverRequestValid dummy objectValue hash ⟨true, edge.1, identity edge.1, callMalloc edge.1 edge.2⟩) :
    ∃ events after result failed costs, NativeGraphPredConstructorRun vertices birthMalloc identity callMalloc dummy objectValue scratch hash registry graph events after result failed costs := by
  obtain ⟨birthEvents, born, middle, birthFailed, births⟩ := nativeGraphPredBirthRun_exists dummy objectValue scratch hash vertices birthMalloc birthValid registry graph ready
  cases birthFailed with
  | true => exact ⟨birthEvents, born, middle, true, [], .birthError births⟩
  | false =>
    have bornReady := (nativeGraphObjectBirthRun_project dummy objectValue scratch hash births
      (nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready)).1
    have valid : ∀ request, request ∈ nativeGraphPredCallRequests (sourceGraphSuccEdges vertices graph) identity callMalloc →
        NativeSetReceiverRequestValid dummy objectValue hash request.request := by
      intro request member
      obtain ⟨edge, included, rfl⟩ := List.mem_map.mp member
      exact callsValid edge included
    have registered : ∀ request, request ∈ nativeGraphPredCallRequests (sourceGraphSuccEdges vertices graph) identity callMalloc →
        ∃ object, middle.refs request.role request.node = some object := by
      intro request member
      obtain ⟨edge, included, rfl⟩ := List.mem_map.mp member
      exact nativeGraphPredBirthRun_registered vertices birthMalloc births rfl edge.2 (endpoints edge included)
    obtain ⟨callEvents, after, result, failed, costs, calls⟩ := nativeGraphCallRun_exists dummy dummyPositive dummyBound objectValue scratch hash _ valid born bornReady.receivers
      middle bornReady.graphValid bornReady.graphReady bornReady.binding registered
    exact ⟨birthEvents ++ callEvents, after, result, failed, costs, .calls births calls⟩

end LNF.Reducible
