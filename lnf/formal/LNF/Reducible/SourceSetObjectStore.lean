module

public import LNF.Reducible.SourceSetStoredMembership

public section

/-! Set-object identity at the ordinary dictionary/set API boundary. Histories
are ghost observations of the SAME receiver's calls, never runtime fields or
supplied final certificates. Fresh identities are successful object-allocation
provenance, not an extra source guard or alternate allocator. Aliases read one
receiver; other identities are framed. Native malloc/block ownership, refcounts,
GC, vendor binding and dynamic object-value changes remain separate obligations.
The driver retains and stops on the actual resize-allocation partial write. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceSetStoredCallsRun_append (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    {requests more : List (SourceSetRequest V)} {state middle : SourceSetStoredState V}
    {branches tags : List PythonSetMutationBranch} {costs charges : List SourceSetCallCost}
    {outcome : SourceSetStoredOutcome V}
    (first : SourceSetStoredCallsRun elementBytes hash hashWord requests state branches (.finished middle) costs)
    (second : SourceSetStoredCallsRun elementBytes hash hashWord more middle tags outcome charges) :
    SourceSetStoredCallsRun elementBytes hash hashWord (requests ++ more) state (branches ++ tags) outcome (costs ++ charges) := by
  generalize outcomeEq : SourceSetStoredOutcome.finished middle = completed at first
  induction first generalizing middle with
  | done => cases outcomeEq; exact second
  | memoryError => cases outcomeEq
  | next call tail ih => exact .next call (ih second outcomeEq)

structure SourceSetObjectRecord (V : Type u) where
  requests : List (SourceSetRequest V)
  branches : List PythonSetMutationBranch
  outcome : SourceSetStoredOutcome V
  costs : List SourceSetCallCost

abbrev SourceSetObjectStore (V : Type u) := Nat → Option (SourceSetObjectRecord V)

@[expose] def sourceSetObjectBirth : SourceSetObjectRecord V := ⟨[], [], .finished sourceSetStoredBirth, []⟩

@[expose] def sourceSetObjectWrite (store : SourceSetObjectStore V) (receiver : Nat) (record : SourceSetObjectRecord V) : SourceSetObjectStore V :=
  fun object => if object = receiver then some record else store object

@[expose] def sourceSetObjectCallRecord (record : SourceSetObjectRecord V) (request : SourceSetRequest V)
    (before after : SourceSetStoredState V) (branch : Option PythonSetMutationBranch) (cost : SourceSetCallCost) : SourceSetObjectRecord V :=
  ⟨record.requests ++ [request], record.branches ++ branch.toList,
    match branch with
    | some _ => .finished after
    | none => .memoryError before after,
    record.costs ++ [cost]⟩

@[expose] def sourceSetObjectRead (store : SourceSetObjectStore V) (reference : Option Nat) : Option (SourceSetStoredState V) :=
  reference.bind fun receiver => (store receiver).map fun record => sourceSetStoredReturned record.outcome

@[expose] def SourceSetObjectRecordValid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (record : SourceSetObjectRecord V) : Prop :=
  SourceSetStoredCallsRun elementBytes hash hashWord record.requests sourceSetStoredBirth record.branches record.outcome record.costs ∧
    ∀ state, record.outcome = .finished state → SourceSetStoredMatches state ∧ SourceSetArrayValid elementBytes hash hashWord objectValue state.array

@[expose] def SourceSetObjectStoreValid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (store : SourceSetObjectStore V) : Prop :=
  ∀ receiver record, store receiver = some record → SourceSetObjectRecordValid elementBytes hash hashWord objectValue record

omit [DecidableEq V] in
theorem sourceSetObjectWrite_self (store : SourceSetObjectStore V) (receiver : Nat) (record : SourceSetObjectRecord V) :
    sourceSetObjectWrite store receiver record receiver = some record := by simp [sourceSetObjectWrite]

omit [DecidableEq V] in
theorem sourceSetObjectWrite_other (store : SourceSetObjectStore V) (receiver other : Nat) (record : SourceSetObjectRecord V)
    (distinct : other ≠ receiver) : sourceSetObjectWrite store receiver record other = store other := by
  simp [sourceSetObjectWrite, distinct]

omit [DecidableEq V] in
theorem sourceSetObjectRead_alias (store : SourceSetObjectStore V) (left right : Option Nat) (same : left = right) :
    sourceSetObjectRead store left = sourceSetObjectRead store right := by rw [same]

omit [DecidableEq V] in
theorem sourceSetObjectRead_write (store : SourceSetObjectStore V) (receiver : Nat) (record : SourceSetObjectRecord V) :
    sourceSetObjectRead (sourceSetObjectWrite store receiver record) (some receiver) = some (sourceSetStoredReturned record.outcome) := by
  simp [sourceSetObjectRead, sourceSetObjectWrite]

omit [DecidableEq V] in
theorem sourceSetObjectRead_frame (store : SourceSetObjectStore V) (receiver other : Nat) (record : SourceSetObjectRecord V)
    (distinct : other ≠ receiver) :
    sourceSetObjectRead (sourceSetObjectWrite store receiver record) (some other) = sourceSetObjectRead store (some other) := by
  simp [sourceSetObjectRead, sourceSetObjectWrite, distinct]

theorem sourceSetObjectBirth_valid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    SourceSetObjectRecordValid elementBytes hash hashWord objectValue (sourceSetObjectBirth (V := V)) := by
  refine ⟨.done _, ?_⟩
  intro state same
  cases same
  refine ⟨sourceSetStoredMatches_birth, ?_, ?_, ?_⟩
  · exact ⟨by change 8 = 2 ^ 3; decide, fun _ => rfl, by intro impossible; cases impossible⟩
  · change PythonSetMetadataValid (sourceSetProbeMetadata (List.replicate 8 (.empty : PythonSetProbeEntry V)))
    rw [sourceSetProbeMetadata_blank]
    exact ⟨by decide, by decide, by decide⟩
  · exact sourceSetProbeInvariant_blank 8 3 hash hashWord objectValue

theorem sourceSetObjectCallRecord_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (record : SourceSetObjectRecord V) (request : SourceSetRequest V) (before after : SourceSetStoredState V)
    (branch : Option PythonSetMutationBranch) (cost : SourceSetCallCost)
    (valid : SourceSetObjectRecordValid elementBytes hash hashWord objectValue record)
    (ready : record.outcome = .finished before) (object : objectValue request.identity = request.query)
    (call : SourceSetStoredCallRun elementBytes hash hashWord request.malloc request.query request.identity request.adding before branch after cost) :
    SourceSetObjectRecordValid elementBytes hash hashWord objectValue (sourceSetObjectCallRecord record request before after branch cost) := by
  have history := valid.1
  rw [ready] at history
  have beforeValid := valid.2 before ready
  cases branch with
  | none =>
    refine ⟨sourceSetStoredCallsRun_append elementBytes hash hashWord history (.memoryError (rest := []) call), ?_⟩
    intro state impossible
    cases impossible
  | some tag =>
    refine ⟨sourceSetStoredCallsRun_append elementBytes hash hashWord history (.next call (.done after)), ?_⟩
    intro state same
    cases same
    have raw := sourceSetStoredCallRun_project elementBytes hash hashWord request.malloc request.query request.identity call beforeValid.1
    exact ⟨sourceSetStoredCallRun_matches elementBytes pointerBytes hash hashWord request.malloc request.query request.identity call
      beforeValid.1 beforeValid.2.1 beforeValid.2.2.1,
      sourceSetMutationCallRun_valid elementBytes pointerBytes hash hashWord request.malloc request.query request.identity objectValue object raw beforeValid.2⟩

inductive SourceSetObjectEvent (V : Type u) where
  | birth (receiver : Nat)
  | call (receiver : Nat) (request : SourceSetRequest V)

inductive SourceSetObjectStep (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    SourceSetObjectEvent V → SourceSetObjectStore V → SourceSetObjectStore V → Bool → Prop where
  | birth (store : SourceSetObjectStore V) (receiver : Nat) : store receiver = none →
      SourceSetObjectStep elementBytes hash hashWord objectValue (.birth receiver) store (sourceSetObjectWrite store receiver sourceSetObjectBirth) false
  | call (store : SourceSetObjectStore V) (receiver : Nat) (record : SourceSetObjectRecord V) (request : SourceSetRequest V)
      (before after : SourceSetStoredState V) (branch : Option PythonSetMutationBranch) (cost : SourceSetCallCost) :
      store receiver = some record → record.outcome = .finished before → objectValue request.identity = request.query →
      SourceSetStoredCallRun elementBytes hash hashWord request.malloc request.query request.identity request.adding before branch after cost →
      SourceSetObjectStep elementBytes hash hashWord objectValue (.call receiver request) store
        (sourceSetObjectWrite store receiver (sourceSetObjectCallRecord record request before after branch cost)) branch.isNone

theorem sourceSetObjectWrite_valid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (store : SourceSetObjectStore V) (receiver : Nat) (record : SourceSetObjectRecord V)
    (valid : SourceSetObjectStoreValid elementBytes hash hashWord objectValue store)
    (newValid : SourceSetObjectRecordValid elementBytes hash hashWord objectValue record) :
    SourceSetObjectStoreValid elementBytes hash hashWord objectValue (sourceSetObjectWrite store receiver record) := by
  intro other result found
  by_cases same : other = receiver
  · subst other
    rw [sourceSetObjectWrite_self] at found
    cases found
    exact newValid
  · rw [sourceSetObjectWrite_other store receiver other record same] at found
    exact valid other result found

theorem sourceSetObjectStep_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {event : SourceSetObjectEvent V} {store result : SourceSetObjectStore V} {failed : Bool}
    (step : SourceSetObjectStep elementBytes hash hashWord objectValue event store result failed)
    (valid : SourceSetObjectStoreValid elementBytes hash hashWord objectValue store) :
    SourceSetObjectStoreValid elementBytes hash hashWord objectValue result := by
  cases step with
  | birth store receiver fresh => exact sourceSetObjectWrite_valid elementBytes hash hashWord objectValue store receiver _ valid (sourceSetObjectBirth_valid _ _ _ _)
  | call store receiver record request before after branch cost found ready object call =>
    exact sourceSetObjectWrite_valid elementBytes hash hashWord objectValue store receiver _ valid
      (sourceSetObjectCallRecord_valid elementBytes pointerBytes hash hashWord objectValue record request before after branch cost
        (valid receiver record found) ready object call)

inductive SourceSetObjectRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    List (SourceSetObjectEvent V) → SourceSetObjectStore V → SourceSetObjectStore V → Bool → Prop where
  | done (store : SourceSetObjectStore V) : SourceSetObjectRun elementBytes hash hashWord objectValue [] store store false
  | next {event : SourceSetObjectEvent V} {events : List (SourceSetObjectEvent V)} {store middle result : SourceSetObjectStore V} {failed : Bool} :
      SourceSetObjectStep elementBytes hash hashWord objectValue event store middle false →
      SourceSetObjectRun elementBytes hash hashWord objectValue events middle result failed →
      SourceSetObjectRun elementBytes hash hashWord objectValue (event :: events) store result failed
  | memoryError {event : SourceSetObjectEvent V} {events : List (SourceSetObjectEvent V)} {store result : SourceSetObjectStore V} :
      SourceSetObjectStep elementBytes hash hashWord objectValue event store result true →
      SourceSetObjectRun elementBytes hash hashWord objectValue (event :: events) store result true

theorem sourceSetObjectRun_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceSetObjectEvent V)} {store result : SourceSetObjectStore V} {failed : Bool}
    (run : SourceSetObjectRun elementBytes hash hashWord objectValue events store result failed) :
    SourceSetObjectStoreValid elementBytes hash hashWord objectValue store → SourceSetObjectStoreValid elementBytes hash hashWord objectValue result := by
  induction run with
  | done => exact fun valid => valid
  | next step tail ih => intro valid; exact ih (sourceSetObjectStep_valid _ pointerBytes _ _ _ step valid)
  | memoryError step => intro valid; exact sourceSetObjectStep_valid _ pointerBytes _ _ _ step valid

theorem sourceSetObjectRun_from_empty (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceSetObjectEvent V)} {result : SourceSetObjectStore V} {failed : Bool}
    (run : SourceSetObjectRun elementBytes hash hashWord objectValue events (fun _ => none) result failed) :
    SourceSetObjectStoreValid elementBytes hash hashWord objectValue result := by
  apply sourceSetObjectRun_valid elementBytes pointerBytes hash hashWord objectValue run
  intro receiver record impossible
  cases impossible

theorem sourceSetObjectRun_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceSetObjectEvent V)} {result : SourceSetObjectStore V} {failed : Bool}
    (run : SourceSetObjectRun elementBytes hash hashWord objectValue events (fun _ => none) result failed)
    (receiver : Nat) (record : SourceSetObjectRecord V) (found : result receiver = some record) :
    SourceSetStoredCallsRun elementBytes hash hashWord record.requests sourceSetStoredBirth record.branches record.outcome record.costs :=
  (sourceSetObjectRun_from_empty elementBytes pointerBytes hash hashWord objectValue run receiver record found).1

theorem sourceSetObjectRun_capacity (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceSetObjectEvent V)} {result : SourceSetObjectStore V} {failed : Bool}
    (run : SourceSetObjectRun elementBytes hash hashWord objectValue events (fun _ => none) result failed)
    (receiver : Nat) (record : SourceSetObjectRecord V) (found : result receiver = some record) :
    (sourceSetStoredReturned record.outcome).array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory record.branches).peakUsed :=
  sourceSetStoredCallsRun_birth_capacity elementBytes pointerBytes hash hashWord
    (sourceSetObjectRun_history elementBytes pointerBytes hash hashWord objectValue run receiver record found)

end LNF.Reducible
