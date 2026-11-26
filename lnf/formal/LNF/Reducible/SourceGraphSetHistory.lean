module

public import LNF.Reducible.SourceGraphSetUpdates

public section

/-! Incoming tables and their historical capacity are derived from fresh object
births and current dictionary receivers through the SAME source call trace.
No completed per-node history or final counter/table certificate is a premise.
Unregistered vertices have the ordinary empty extension, never an allocated
phantom graph object. Native heap/dictionary/callback/copy/pruning and concrete
hash/type/ABI realization remain separate obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def SourceGraphSetStateReady (state : SourceGraphSetState V) : Prop :=
  ∀ receiver record, state.store receiver = some record → ∃ stored, record.outcome = .finished stored

omit [DecidableEq V] in
theorem sourceGraphSetWrite_ready (state : SourceGraphSetState V) (receiver : Nat) (record : SourceSetObjectRecord V)
    (ready : SourceGraphSetStateReady state) (finished : ∃ stored, record.outcome = .finished stored) :
    SourceGraphSetStateReady (sourceGraphSetWrite state receiver record) := by
  intro other result found
  change sourceSetObjectWrite state.store receiver record other = some result at found
  by_cases same : other = receiver
  · subst other
    rw [sourceSetObjectWrite_self] at found
    cases found
    exact finished
  · rw [sourceSetObjectWrite_other state.store receiver other record same] at found
    exact ready other result found

theorem sourceGraphSetStep_ready (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {event : SourceGraphSetEvent V} {state result : SourceGraphSetState V} {failed : Bool}
    (step : SourceGraphSetStep elementBytes hash hashWord objectValue event state result failed) (ok : failed = false)
    (ready : SourceGraphSetStateReady state) : SourceGraphSetStateReady result := by
  cases step with
  | birth state role node receiver fresh =>
    exact sourceGraphSetWrite_ready state receiver sourceSetObjectBirth ready ⟨sourceSetStoredBirth, rfl⟩
  | call state role node receiver record request before after branch cost reference found normal object call =>
    cases branch with
    | none => cases ok
    | some tag => exact sourceGraphSetWrite_ready state receiver _ ready ⟨after, rfl⟩

theorem sourceGraphSetRun_ready (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events state result failed) :
    failed = false → SourceGraphSetStateReady state → SourceGraphSetStateReady result := by
  induction run with
  | done => intro _ ready; exact ready
  | next step tail ih => intro ok ready; exact ih ok (sourceGraphSetStep_ready _ _ _ _ step rfl ready)
  | error step => intro impossible; cases impossible

theorem sourceGraphSetRun_from_empty_ready (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events sourceGraphSetEmpty result false) : SourceGraphSetStateReady result := by
  apply sourceGraphSetRun_ready elementBytes hash hashWord objectValue run rfl
  intro receiver record impossible
  cases impossible

@[expose] def sourceGraphSetObservedRecord (state : SourceGraphSetState V) (role : Bool) (node : V) : SourceSetObjectRecord V :=
  ((state.refs role node).bind state.store).getD sourceSetObjectBirth

@[expose] def sourceGraphIncomingTables (state : SourceGraphSetState V) (node : V) : List (PythonSetSlot V) :=
  (sourceSetStoredReturned (sourceGraphSetObservedRecord state false node).outcome).array.entries.map sourceSetProbeSlot

@[expose] def sourceGraphIncomingBranches (state : SourceGraphSetState V) (node : V) : List PythonSetMutationBranch :=
  (sourceGraphSetObservedRecord state false node).branches

theorem sourceGraphSetObservedRecord_valid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (role : Bool) (node : V) :
    SourceSetObjectRecordValid elementBytes hash hashWord objectValue (sourceGraphSetObservedRecord state role node) := by
  cases reference : state.refs role node with
  | none => simpa [sourceGraphSetObservedRecord, reference] using sourceSetObjectBirth_valid elementBytes hash hashWord objectValue
  | some receiver =>
    obtain ⟨record, found⟩ := valid.2.1 role node receiver reference
    simpa [sourceGraphSetObservedRecord, reference, found] using valid.1 receiver record found

omit [DecidableEq V] in
theorem sourceGraphSetObservedRecord_ready (state : SourceGraphSetState V) (ready : SourceGraphSetStateReady state) (role : Bool) (node : V) :
    ∃ stored, (sourceGraphSetObservedRecord state role node).outcome = .finished stored := by
  cases reference : state.refs role node with
  | none => exact ⟨sourceSetStoredBirth, by simp [sourceGraphSetObservedRecord, reference, sourceSetObjectBirth]⟩
  | some receiver =>
    cases found : state.store receiver with
    | none => exact ⟨sourceSetStoredBirth, by simp [sourceGraphSetObservedRecord, reference, found, sourceSetObjectBirth]⟩
    | some record => simpa [sourceGraphSetObservedRecord, reference, found] using ready receiver record found

omit [DecidableEq V] in
theorem sourceGraphIncomingTables_keys (state : SourceGraphSetState V) (node : V) :
    pythonSetKeys (sourceGraphIncomingTables state node) = sourceGraphSetKeys state false node := by
  cases reference : state.refs false node with
  | none => simp [sourceGraphIncomingTables, sourceGraphSetObservedRecord, sourceGraphSetKeys, reference, sourceSetObjectBirth,
      sourceSetStoredReturned, sourceSetStoredBirth, sourceSetArrayBirth, sourceSetProbeSlot, pythonSetKeys, pythonSetSlotKey]
  | some receiver =>
    cases found : state.store receiver with
    | none => simp [sourceGraphIncomingTables, sourceGraphSetObservedRecord, sourceGraphSetKeys, reference, found, sourceSetObjectBirth,
        sourceSetStoredReturned, sourceSetStoredBirth, sourceSetArrayBirth, sourceSetProbeSlot, pythonSetKeys, pythonSetSlotKey]
    | some record => simp [sourceGraphIncomingTables, sourceGraphSetObservedRecord, sourceGraphSetKeys, reference, found, sourceSetProbeKeys]

theorem sourceGraphSetRun_incoming_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events sourceGraphSetEmpty result false) :
    SourceSetHistoryRepresentation (sourceGraphIncomingTables result) (sourceGraphIncomingBranches result) := by
  have valid := sourceGraphSetRun_from_empty elementBytes pointerBytes hash hashWord objectValue run
  have ready := sourceGraphSetRun_from_empty_ready elementBytes hash hashWord objectValue run
  intro node
  have recordValid := sourceGraphSetObservedRecord_valid elementBytes hash hashWord objectValue result valid false node
  obtain ⟨stored, finished⟩ := sourceGraphSetObservedRecord_ready result ready false node
  have history := recordValid.1
  rw [finished] at history
  have matching := (recordValid.2 stored finished).1
  have computed := matching.symm.trans (sourceSetStoredCallsRun_birth_metadata elementBytes pointerBytes hash hashWord history)
  change (sourceGraphIncomingTables result node).length = _ ∧ (pythonSetKeys (sourceGraphIncomingTables result node)).length = _ ∧
    pythonSetFilledSlots (sourceGraphIncomingTables result node) = _
  simp only [sourceGraphIncomingTables, sourceGraphIncomingBranches, finished, sourceSetStoredReturned]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.length_map, sourceSetProbeMetadata] using congrArg PythonSetMetadata.capacity computed
  · exact congrArg PythonSetMetadata.used computed
  · exact congrArg PythonSetMetadata.filled computed

theorem sourceGraphSetRun_incoming_capacity_sum (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events sourceGraphSetEmpty result false) (vertices : List V) :
    vertexWeightSum (sourceSetCapacity (sourceGraphIncomingTables result)) vertices ≤ sourceSetHistoricalCapacityBound vertices (sourceGraphIncomingBranches result) :=
  sourceSetHistoryRepresentation_sum vertices _ _ (sourceGraphSetRun_incoming_history elementBytes pointerBytes hash hashWord objectValue run)

end LNF.Reducible
