module

public import LNF.Reducible.SourceNativeSetRegistryHistory
public import LNF.Reducible.SourceGraphSetConstructors

public section

/-! Bind the SAME shared native receiver call to the literal graph succ/pred
dictionary reference and observed object record. Native fields and API history
update together, including remove-missing and allocation-error distinctions.
Dictionary allocation/byte/refcount/GC implementation remains an API boundary. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def NativeGraphSetBinding (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) : Prop :=
  ∀ object record, graph.store object = some record →
    ∃ table, registry.records object = some (table, sourceSetStoredReturned record.outcome)

@[expose] def nativeGraphSourceRequest (request : NativeSetReceiverRequest V) (receiver : NativeSetReceiverState V) : SourceSetRequest V :=
  ⟨request.adding, request.query, request.identity, request.malloc receiver⟩

omit [DecidableEq V] in
theorem sourceSetObjectCallRecord_native_returned (record : SourceSetObjectRecord V) (request : SourceSetRequest V)
    (before after : SourceSetStoredState V) (branch : Option PythonSetMutationBranch) (cost : SourceSetCallCost) :
    sourceSetStoredReturned (sourceSetObjectCallRecord record request before after branch cost).outcome = after := by
  cases branch <;> rfl

omit [DecidableEq V] in
theorem nativeGraphSetBinding_write (registry : NativeSetRegistry V) (graph : SourceGraphSetState V) (binding : NativeGraphSetBinding registry graph)
    (object : Nat) (record : SourceSetObjectRecord V) (request : SourceSetRequest V) (before : SourceSetStoredState V)
    (branch : Option PythonSetMutationBranch) (result : NativeSetResizeDriverResult V) (cost : SourceSetCallCost) :
    NativeGraphSetBinding (nativeSetRegistryWrite registry object result)
      (sourceGraphSetWrite graph object (sourceSetObjectCallRecord record request before result.state branch cost)) := by
  intro other observed found
  by_cases same : other = object
  · subst other
    change sourceSetObjectWrite graph.store object _ object = some observed at found
    rw [sourceSetObjectWrite_self] at found
    cases found
    refine ⟨result.destination, ?_⟩
    rw [sourceSetObjectCallRecord_native_returned]
    exact nativeSetRegistryWrite_self registry object result
  · change sourceSetObjectWrite graph.store object _ other = some observed at found
    rw [sourceSetObjectWrite_other _ _ _ _ same] at found
    obtain ⟨table, represented⟩ := binding other observed found
    exact ⟨table, (nativeSetRegistryWrite_other registry object other result same).trans represented⟩

theorem nativeGraphSetCall_exists (dummy : Nat) (dummyPositive : 0 < dummy) (dummyBound : dummy < 2 ^ 64) (objectValue : Nat → V)
    (scratch : Nat) (hash : V → Int) (registry : NativeSetRegistry V) (nativeReady : NativeSetRegistryReady dummy objectValue scratch registry)
    (graph : SourceGraphSetState V) (binding : NativeGraphSetBinding registry graph) (role : Bool) (node : V) (object : Nat)
    (reference : graph.refs role node = some object) (record : SourceSetObjectRecord V) (found : graph.store object = some record)
    (before : SourceSetStoredState V) (completed : record.outcome = .finished before)
    (request : NativeSetReceiverRequest V) (valid : NativeSetReceiverRequestValid dummy objectValue hash request) :
    ∃ table branch result cost,
      registry.records object = some (table, before) ∧
      NativeSetRegistryCall dummy objectValue scratch hash object request registry branch result cost ∧
      SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue
        (.call role node (nativeGraphSourceRequest request (nativeSetRegistryReceiver registry table before))) graph
        (sourceGraphSetWrite graph object (sourceSetObjectCallRecord record (nativeGraphSourceRequest request (nativeSetRegistryReceiver registry table before)) before result.state branch cost))
        (sourceSetMethodFailed request.adding branch) ∧
      NativeGraphSetBinding (nativeSetRegistryWrite registry object result)
        (sourceGraphSetWrite graph object (sourceSetObjectCallRecord record (nativeGraphSourceRequest request (nativeSetRegistryReceiver registry table before)) before result.state branch cost)) ∧
      NativeSetRegistrySeparated scratch (nativeSetRegistryWrite registry object result) ∧
      (∀ tag, branch = some tag → NativeSetRegistryReady dummy objectValue scratch (nativeSetRegistryWrite registry object result)) := by
  obtain ⟨table, nativeRecord⟩ := binding object record found
  have present : registry.records object = some (table, before) := by simpa only [completed, sourceSetStoredReturned] using nativeRecord
  obtain ⟨branch, result, cost, call, separated, normal, peers⟩ := nativeSetRegistryCall_exists dummy dummyPositive dummyBound objectValue scratch hash registry nativeReady
    object table before present request valid
  obtain ⟨observedTable, observedState, observed, nativeCall, geometry, frames⟩ := call
  have same : (table, before) = (observedTable, observedState) := Option.some.inj (present.symm.trans observed)
  cases same
  have source := nativeSetReceiverCall_source dummy objectValue object scratch hash request (nativeSetRegistryReceiver registry table before) nativeCall
  have step : SourceGraphSetStep 16 hash nativeSetHashWord64 objectValue
      (.call role node (nativeGraphSourceRequest request (nativeSetRegistryReceiver registry table before))) graph
      (sourceGraphSetWrite graph object (sourceSetObjectCallRecord record (nativeGraphSourceRequest request (nativeSetRegistryReceiver registry table before)) before result.state branch cost))
      (sourceSetMethodFailed request.adding branch) :=
    .call graph role node object record _ before result.state branch cost reference found completed valid.entry.2.2.2.1 source
  exact ⟨table, branch, result, cost, present, ⟨table, before, present, nativeCall, geometry, frames⟩, step,
    nativeGraphSetBinding_write registry graph binding object record _ before branch result cost, separated, normal⟩

end LNF.Reducible
