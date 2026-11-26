module

public import LNF.Reducible.SourceGraphSetConstructors

public section

/-! Dictionary unbinding, retained aliases and successful final object release
at the ordinary identity/API boundary. Drop is primitive lifetime provenance,
not a source branch or a new runtime guard. A retained object keeps its observed
history; a released identity is absent and may be reused by a later fresh birth,
whose history starts empty. Native DECREF/destructor/block realization remains
open. Every remaining graph receiver is framed through derived injectivity. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceSetObjectErase (store : SourceSetObjectStore V) (receiver : Nat) : SourceSetObjectStore V :=
  fun other => if other = receiver then none else store other

@[expose] def sourceGraphSetUnbind (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) (drop : Bool) : SourceGraphSetState V :=
  ⟨fun otherRole otherNode => if otherRole = role ∧ otherNode = node then none else state.refs otherRole otherNode,
    if drop then sourceSetObjectErase state.store receiver else state.store⟩

@[expose] def SourceSetReleaseProvenance {A : Type} (externalRefs : A → Option Nat) (receiver : Nat) (drop : Bool) : Prop :=
  drop = true → ∀ alias, externalRefs alias ≠ some receiver

omit [DecidableEq V] in
theorem sourceSetObjectErase_self (store : SourceSetObjectStore V) (receiver : Nat) : sourceSetObjectErase store receiver receiver = none := by
  simp [sourceSetObjectErase]

omit [DecidableEq V] in
theorem sourceSetObjectErase_other (store : SourceSetObjectStore V) (receiver other : Nat) (distinct : other ≠ receiver) :
    sourceSetObjectErase store receiver other = store other := by simp [sourceSetObjectErase, distinct]

theorem sourceSetObjectErase_valid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (store : SourceSetObjectStore V) (receiver : Nat) (valid : SourceSetObjectStoreValid elementBytes hash hashWord objectValue store) :
    SourceSetObjectStoreValid elementBytes hash hashWord objectValue (sourceSetObjectErase store receiver) := by
  intro other record found
  by_cases same : other = receiver
  · subst other
    rw [sourceSetObjectErase_self] at found
    cases found
  · rw [sourceSetObjectErase_other store receiver other same] at found
    exact valid other record found

theorem sourceGraphSetUnbind_self (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) (drop : Bool) :
    (sourceGraphSetUnbind state role node receiver drop).refs role node = none := by simp [sourceGraphSetUnbind]

theorem sourceGraphSetUnbind_refs (state : SourceGraphSetState V) (role otherRole : Bool) (node otherNode : V) (receiver : Nat) (drop : Bool)
    (distinct : ¬ (otherRole = role ∧ otherNode = node)) :
    (sourceGraphSetUnbind state role node receiver drop).refs otherRole otherNode = state.refs otherRole otherNode := by
  simp [sourceGraphSetUnbind, distinct]

theorem sourceGraphSetUnbind_valid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) (drop : Bool)
    (reference : state.refs role node = some receiver) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue (sourceGraphSetUnbind state role node receiver drop) := by
  refine ⟨?_, ?_, ?_⟩
  · cases drop with
    | false => exact valid.1
    | true => exact sourceSetObjectErase_valid _ _ _ _ _ _ valid.1
  · intro otherRole otherNode other found
    by_cases atRemoved : otherRole = role ∧ otherNode = node
    · simp [sourceGraphSetUnbind, atRemoved] at found
    · rw [sourceGraphSetUnbind_refs state role otherRole node otherNode receiver drop atRemoved] at found
      obtain ⟨record, allocated⟩ := valid.2.1 otherRole otherNode other found
      have distinct : other ≠ receiver := by
        intro same
        subst other
        exact atRemoved (valid.2.2 otherRole otherNode role node receiver found reference)
      refine ⟨record, ?_⟩
      cases drop with
      | false => exact allocated
      | true => exact (sourceSetObjectErase_other state.store receiver other distinct).trans allocated
  · intro r x s y object first second
    by_cases atFirst : r = role ∧ x = node
    · simp [sourceGraphSetUnbind, atFirst] at first
    · rw [sourceGraphSetUnbind_refs state role r node x receiver drop atFirst] at first
      by_cases atSecond : s = role ∧ y = node
      · simp [sourceGraphSetUnbind, atSecond] at second
      · rw [sourceGraphSetUnbind_refs state role s node y receiver drop atSecond] at second
        exact valid.2.2 r x s y object first second

theorem sourceGraphSetUnbind_ready (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) (drop : Bool)
    (ready : SourceGraphSetStateReady state) : SourceGraphSetStateReady (sourceGraphSetUnbind state role node receiver drop) := by
  intro other record found
  cases drop with
  | false => exact ready other record found
  | true =>
    change sourceSetObjectErase state.store receiver other = some record at found
    by_cases same : other = receiver
    · subst other
      rw [sourceSetObjectErase_self] at found
      cases found
    · rw [sourceSetObjectErase_other state.store receiver other same] at found
      exact ready other record found

theorem sourceGraphSetUnbind_frame (state : SourceGraphSetState V) (role otherRole : Bool) (node otherNode : V) (receiver : Nat) (drop : Bool)
    (reference : state.refs role node = some receiver) (unique : SourceGraphSetRefsUnique state)
    (distinct : ¬ (otherRole = role ∧ otherNode = node)) :
    sourceGraphSetKeys (sourceGraphSetUnbind state role node receiver drop) otherRole otherNode = sourceGraphSetKeys state otherRole otherNode := by
  have refs := sourceGraphSetUnbind_refs state role otherRole node otherNode receiver drop distinct
  unfold sourceGraphSetKeys
  rw [refs]
  cases otherRef : state.refs otherRole otherNode with
  | none => rfl
  | some other =>
    have objects : other ≠ receiver := by
      intro same
      subst other
      exact distinct (unique otherRole otherNode role node receiver otherRef reference)
    cases drop with
    | false => rfl
    | true => simp [sourceGraphSetUnbind, sourceSetObjectErase, objects]

theorem sourceGraphSetUnbind_alias_frame {A : Type} (externalRefs : A → Option Nat) (state : SourceGraphSetState V)
    (role : Bool) (node : V) (receiver : Nat) (drop : Bool) (provenance : SourceSetReleaseProvenance externalRefs receiver drop) (alias : A) :
    sourceSetObjectRead (sourceGraphSetUnbind state role node receiver drop).store (externalRefs alias) = sourceSetObjectRead state.store (externalRefs alias) := by
  cases drop with
  | false => rfl
  | true =>
    cases reference : externalRefs alias with
    | none => rfl
    | some other =>
      have distinct : other ≠ receiver := by
        intro same
        subst other
        exact provenance rfl alias reference
      simp [sourceSetObjectRead, sourceGraphSetUnbind, sourceSetObjectErase, distinct]

inductive SourceGraphLifetimeEvent (V : Type u) where
  | ordinary (event : SourceGraphSetEvent V)
  | unbind (role : Bool) (node : V) (drop : Bool)

inductive SourceGraphLifetimeStep (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) :
    SourceGraphLifetimeEvent V → SourceGraphSetState V → SourceGraphSetState V → Bool → Prop where
  | ordinary {event : SourceGraphSetEvent V} {state result : SourceGraphSetState V} {failed : Bool} :
      SourceGraphSetStep elementBytes hash hashWord objectValue event state result failed →
      SourceGraphLifetimeStep elementBytes hash hashWord objectValue externalRefs (.ordinary event) state result failed
  | unbind (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) (drop : Bool) :
      state.refs role node = some receiver → SourceSetReleaseProvenance externalRefs receiver drop →
      SourceGraphLifetimeStep elementBytes hash hashWord objectValue externalRefs (.unbind role node drop) state
        (sourceGraphSetUnbind state role node receiver drop) false

theorem sourceGraphLifetimeStep_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) {A : Type} (externalRefs : A → Option Nat)
    {event : SourceGraphLifetimeEvent V} {state result : SourceGraphSetState V} {failed : Bool}
    (step : SourceGraphLifetimeStep elementBytes hash hashWord objectValue externalRefs event state result failed)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) : SourceGraphSetStateValid elementBytes hash hashWord objectValue result := by
  cases step with
  | ordinary actual => exact sourceGraphSetStep_valid _ pointerBytes _ _ _ actual valid
  | unbind state role node receiver drop reference provenance => exact sourceGraphSetUnbind_valid _ _ _ _ state role node receiver drop reference valid

theorem sourceGraphLifetimeStep_ready (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) {event : SourceGraphLifetimeEvent V} {state result : SourceGraphSetState V} {failed : Bool}
    (step : SourceGraphLifetimeStep elementBytes hash hashWord objectValue externalRefs event state result failed) (ok : failed = false)
    (ready : SourceGraphSetStateReady state) : SourceGraphSetStateReady result := by
  cases step with
  | ordinary actual => exact sourceGraphSetStep_ready _ _ _ _ actual ok ready
  | unbind state role node receiver drop reference provenance => exact sourceGraphSetUnbind_ready state role node receiver drop ready

inductive SourceGraphLifetimeRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) :
    List (SourceGraphLifetimeEvent V) → SourceGraphSetState V → SourceGraphSetState V → Bool → Prop where
  | done (state : SourceGraphSetState V) : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs [] state state false
  | next {event : SourceGraphLifetimeEvent V} {events : List (SourceGraphLifetimeEvent V)} {state middle result : SourceGraphSetState V} {failed : Bool} :
      SourceGraphLifetimeStep elementBytes hash hashWord objectValue externalRefs event state middle false →
      SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events middle result failed →
      SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs (event :: events) state result failed
  | error {event : SourceGraphLifetimeEvent V} {events : List (SourceGraphLifetimeEvent V)} {state result : SourceGraphSetState V} :
      SourceGraphLifetimeStep elementBytes hash hashWord objectValue externalRefs event state result true →
      SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs (event :: events) state result true

theorem sourceGraphLifetimeRun_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) {A : Type} (externalRefs : A → Option Nat)
    {events : List (SourceGraphLifetimeEvent V)} {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events state result failed) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue state → SourceGraphSetStateValid elementBytes hash hashWord objectValue result := by
  induction run with
  | done => exact fun valid => valid
  | next step tail ih => intro valid; exact ih (sourceGraphLifetimeStep_valid _ pointerBytes _ _ _ _ step valid)
  | error step => intro valid; exact sourceGraphLifetimeStep_valid _ pointerBytes _ _ _ _ step valid

theorem sourceGraphLifetimeRun_ready (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) {events : List (SourceGraphLifetimeEvent V)} {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events state result failed) :
    failed = false → SourceGraphSetStateReady state → SourceGraphSetStateReady result := by
  induction run with
  | done => intro _ ready; exact ready
  | next step tail ih => intro ok ready; exact ih ok (sourceGraphLifetimeStep_ready _ _ _ _ _ step rfl ready)
  | error step => intro impossible; cases impossible

theorem sourceGraphLifetimeRun_from_empty (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) {A : Type} (externalRefs : A → Option Nat)
    {events : List (SourceGraphLifetimeEvent V)} {result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events sourceGraphSetEmpty result failed) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue result :=
  sourceGraphLifetimeRun_valid _ pointerBytes _ _ _ _ run (sourceGraphSetEmpty_valid _ _ _ _)

theorem sourceGraphLifetimeRun_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) {A : Type} (externalRefs : A → Option Nat)
    {events : List (SourceGraphLifetimeEvent V)} {result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events sourceGraphSetEmpty result failed)
    (receiver : Nat) (record : SourceSetObjectRecord V) (found : result.store receiver = some record) :
    SourceSetStoredCallsRun elementBytes hash hashWord record.requests sourceSetStoredBirth record.branches record.outcome record.costs :=
  ((sourceGraphLifetimeRun_from_empty _ pointerBytes _ _ _ _ run).1 receiver record found).1

theorem sourceGraphLifetimeRun_capacity (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) {A : Type} (externalRefs : A → Option Nat)
    {events : List (SourceGraphLifetimeEvent V)} {result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events sourceGraphSetEmpty result failed)
    (receiver : Nat) (record : SourceSetObjectRecord V) (found : result.store receiver = some record) :
    (sourceSetStoredReturned record.outcome).array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory record.branches).peakUsed :=
  sourceSetStoredCallsRun_birth_capacity _ pointerBytes _ _ (sourceGraphLifetimeRun_history _ pointerBytes _ _ _ _ run receiver record found)

theorem sourceGraphSetState_incoming_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (state : SourceGraphSetState V)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state) :
    SourceSetHistoryRepresentation (sourceGraphIncomingTables state) (sourceGraphIncomingBranches state) := by
  intro node
  have recordValid := sourceGraphSetObservedRecord_valid elementBytes hash hashWord objectValue state valid false node
  obtain ⟨stored, finished⟩ := sourceGraphSetObservedRecord_ready state ready false node
  have history := recordValid.1
  rw [finished] at history
  have matching := (recordValid.2 stored finished).1
  have computed := matching.symm.trans (sourceSetStoredCallsRun_birth_metadata elementBytes pointerBytes hash hashWord history)
  change (sourceGraphIncomingTables state node).length = _ ∧ (pythonSetKeys (sourceGraphIncomingTables state node)).length = _ ∧
    pythonSetFilledSlots (sourceGraphIncomingTables state node) = _
  simp only [sourceGraphIncomingTables, sourceGraphIncomingBranches, finished, sourceSetStoredReturned]
  refine ⟨?_, ?_, ?_⟩
  · simpa only [List.length_map, sourceSetProbeMetadata] using congrArg PythonSetMetadata.capacity computed
  · exact congrArg PythonSetMetadata.used computed
  · exact congrArg PythonSetMetadata.filled computed

theorem sourceGraphLifetimeRun_incoming_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) {A : Type} (externalRefs : A → Option Nat)
    {events : List (SourceGraphLifetimeEvent V)} {result : SourceGraphSetState V}
    (run : SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs events sourceGraphSetEmpty result false) :
    SourceSetHistoryRepresentation (sourceGraphIncomingTables result) (sourceGraphIncomingBranches result) := by
  apply sourceGraphSetState_incoming_history _ pointerBytes _ _ _ result (sourceGraphLifetimeRun_from_empty _ pointerBytes _ _ _ _ run)
  apply sourceGraphLifetimeRun_ready _ _ _ _ _ run rfl
  intro receiver record impossible
  cases impossible

theorem sourceGraphSetUnbind_rebirth (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) :
    SourceGraphSetStep elementBytes hash hashWord objectValue (.birth role node receiver) (sourceGraphSetUnbind state role node receiver true)
      (sourceGraphSetBirth (sourceGraphSetUnbind state role node receiver true) role node receiver) false ∧
    (sourceGraphSetBirth (sourceGraphSetUnbind state role node receiver true) role node receiver).store receiver = some sourceSetObjectBirth :=
  ⟨.birth _ role node receiver (sourceSetObjectErase_self _ _), sourceSetObjectWrite_self _ _ _⟩

end LNF.Reducible
