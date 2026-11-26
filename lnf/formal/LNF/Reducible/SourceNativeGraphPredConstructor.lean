module

public import LNF.Reducible.SourceNativeGraphPredBirthProgram
import LNF.Reducible.SourceGraphPredNestedIterator

public section

/-! The constructed native pred birth/add prefix derives normal incoming
membership and all-outcome outgoing record frames. Source events and calls use
the actual current native receivers; no final adjacency/history is assumed.
Literal native iterator reads and dictionary/object implementation stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem nativeGraphPredCallStep_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (a b : V) (identity : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash ⟨false, b, ⟨true, a, identity, malloc⟩⟩ registry graph after result event failed cost) (ok : failed = false)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ (key = a ∧ node = b) ∨ key ∈ sourceGraphSetKeys graph false node := by
  cases step with
  | call object table record before branch result cost reference found completed present call source =>
    have normal := source
    rw [ok] at normal
    exact sourceGraphPredAddStep_membership 16 hash nativeSetHashWord64 objectValue a b identity _ normal valid node key

theorem nativeGraphPredCallStep_outgoing (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (a b : V) (identity : Nat) (malloc : NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {event : SourceGraphSetEvent V} {failed : Bool} {cost : SourceSetCallCost}
    (step : NativeGraphCallStep dummy objectValue scratch hash ⟨false, b, ⟨true, a, identity, malloc⟩⟩ registry graph after result event failed cost)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  cases step with
  | call object table record before branch result cost reference found completed present call source =>
    exact sourceGraphSetStep_observed_frame 16 hash nativeSetHashWord64 objectValue source valid.2.2 true node
      (by intro impossible; cases congrArg Prod.fst impossible)

theorem nativeGraphPredCallRun_outgoing (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (edges : List (V × V)) (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {costs : List SourceSetCallCost}
    (run : NativeGraphCallRun dummy objectValue scratch hash (nativeGraphPredCallRequests edges identity malloc) registry graph events after result failed costs)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (binding : NativeGraphSetBinding registry graph)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node : V) :
    sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  induction edges generalizing registry graph result events costs with
  | nil => cases run with | done => rfl
  | cons edge rest ih =>
    cases run with
    | error step => exact nativeGraphPredCallStep_outgoing dummy objectValue scratch hash edge.1 edge.2 (identity edge.1) (malloc edge.1 edge.2) step valid node
    | next step tail =>
      obtain ⟨nextBinding, separated, nextReady, source, refs⟩ := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready binding
      have framed := nativeGraphPredCallStep_outgoing dummy objectValue scratch hash edge.1 edge.2 (identity edge.1) (malloc edge.1 edge.2) step valid node
      exact (ih tail (nextReady rfl) nextBinding (sourceGraphSetStep_valid 16 (by omega) hash nativeSetHashWord64 objectValue source valid)).trans framed

theorem nativeGraphPredCallRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (edges : List (V × V)) (identity : V → Nat) (malloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {costs : List SourceSetCallCost}
    (run : NativeGraphCallRun dummy objectValue scratch hash (nativeGraphPredCallRequests edges identity malloc) registry graph events after result false costs)
    (ready : NativeSetRegistryReady dummy objectValue scratch registry) (binding : NativeGraphSetBinding registry graph)
    (valid : SourceGraphSetStateValid 16 hash nativeSetHashWord64 objectValue graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ sourceGraphSetKeys graph false node ∨ (key, node) ∈ edges := by
  induction edges generalizing registry graph result events costs with
  | nil => cases run with | done => simp
  | cons edge rest ih =>
    cases run with
    | next step tail =>
      obtain ⟨nextBinding, separated, nextReady, source, refs⟩ := nativeGraphCallStep_preserves dummy objectValue scratch hash step ready binding
      rw [ih tail (nextReady rfl) nextBinding (sourceGraphSetStep_valid 16 (by omega) hash nativeSetHashWord64 objectValue source valid),
        nativeGraphPredCallStep_membership dummy objectValue scratch hash edge.1 edge.2 (identity edge.1) (malloc edge.1 edge.2) step rfl valid node key]
      cases edge
      simp only [List.mem_cons, Prod.mk.injEq, or_assoc, or_comm, or_left_comm]

theorem nativeGraphPredConstructorRun_project (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (callMalloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {failed : Bool} {costs : List SourceSetCallCost}
    (run : NativeGraphPredConstructorRun vertices birthMalloc identity callMalloc dummy objectValue scratch hash registry graph events after result failed costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) :
    NativeGraphSetBinding after result ∧ NativeSetRegistrySeparated scratch after ∧
      (∃ methodFailed, (methodFailed = true → failed = true) ∧
        SourceGraphSetRun 16 hash nativeSetHashWord64 objectValue events (sourceGraphPredDictionaryInit graph) result methodFailed) ∧
      costs.length ≤ (sourceGraphSuccEdges vertices graph).length ∧
      ∀ node, sourceGraphSetObservedRecord result true node = sourceGraphSetObservedRecord graph true node := by
  have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
  have initialFrame : ∀ node, sourceGraphSetObservedRecord (sourceGraphPredDictionaryInit graph) true node = sourceGraphSetObservedRecord graph true node := by
    intro node
    simp [sourceGraphSetObservedRecord, sourceGraphPredDictionaryInit]
  cases run with
  | birthError births =>
    obtain ⟨afterReady, source⟩ := nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial
    have frames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    exact ⟨afterReady.binding, afterReady.receivers.separated, ⟨false, (by intro impossible; cases impossible), source⟩,
      Nat.zero_le _, fun node => (frames node).trans (initialFrame node)⟩
  | calls births calls =>
    obtain ⟨bornReady, birthSource⟩ := nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial
    obtain ⟨binding, separated, callSource⟩ := nativeGraphCallRun_projection dummy objectValue scratch hash calls bornReady.receivers bornReady.binding
    have birthFrames := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).1
    have callFrames := nativeGraphPredCallRun_outgoing dummy objectValue scratch hash _ identity callMalloc calls bornReady.receivers bornReady.binding bornReady.graphValid
    exact ⟨binding, separated, ⟨_, id, sourceGraphSetRun_append 16 hash nativeSetHashWord64 objectValue birthSource callSource⟩,
      (by simpa only [nativeGraphPredCallRequests, List.length_map] using (nativeGraphCallRun_counts dummy objectValue scratch hash calls).2),
      fun node => (callFrames node).trans ((birthFrames node).trans (initialFrame node))⟩

theorem nativeGraphPredConstructorRun_membership (dummy : Nat) (objectValue : Nat → V) (scratch : Nat) (hash : V → Int)
    (vertices : List V) (birthMalloc : V → NativeSetRegistry V → Option Nat) (identity : V → Nat)
    (callMalloc : V → V → NativeSetReceiverState V → Nat → Option Nat)
    {registry after : NativeSetRegistry V} {graph result : SourceGraphSetState V} {events : List (SourceGraphSetEvent V)} {costs : List SourceSetCallCost}
    (run : NativeGraphPredConstructorRun vertices birthMalloc identity callMalloc dummy objectValue scratch hash registry graph events after result false costs)
    (ready : NativeGraphClientReady dummy objectValue scratch hash registry graph) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔ key ∈ vertices ∧ node ∈ sourceGraphSetKeys graph true key := by
  cases run with
  | calls births calls =>
    have initial := nativeGraphPredDictionaryInit_ready dummy objectValue scratch hash registry graph ready
    have bornReady := (nativeGraphObjectBirthRun_project dummy objectValue scratch hash births initial).1
    have empty := (nativeGraphPredBirthRun_frames dummy objectValue scratch hash vertices birthMalloc births initial).2
      (fun query => (sourceGraphPredDictionaryInit_keys graph query).1)
    rw [nativeGraphPredCallRun_membership dummy objectValue scratch hash _ identity callMalloc calls bornReady.receivers bornReady.binding bornReady.graphValid node key,
      empty node]
    simp only [List.not_mem_nil, false_or, sourceGraphSuccEdges_membership]

end LNF.Reducible
