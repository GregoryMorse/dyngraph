module

public import LNF.Reducible.SourceSetObjectStore

public section

/-! Ordinary source dictionary references to actual set-object identities.
True is succ, false is pred. Birth records successful fresh set allocation and
one dictionary assignment; calls resolve the current receiver and run its SAME
stored-field kernel. Dictionary allocation/error, native heap/refcount/GC and
callback side effects remain open. Missing remove raises KeyError; allocation
failure retains the actual partial set write. Root and endpoint birth orders
and the two receiver calls are literal graph.py prefixes, before node pruning. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

structure SourceGraphSetState (V : Type u) where
  refs : Bool → V → Option Nat
  store : SourceSetObjectStore V

@[expose] def sourceGraphSetEmpty : SourceGraphSetState V := ⟨fun _ _ => none, fun _ => none⟩

@[expose] def sourceGraphSetBirth (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) : SourceGraphSetState V :=
  ⟨fun otherRole otherNode => if otherRole = role ∧ otherNode = node then some receiver else state.refs otherRole otherNode,
    sourceSetObjectWrite state.store receiver sourceSetObjectBirth⟩

@[expose] def sourceGraphSetWrite (state : SourceGraphSetState V) (receiver : Nat) (record : SourceSetObjectRecord V) : SourceGraphSetState V :=
  { state with store := sourceSetObjectWrite state.store receiver record }

@[expose] def SourceGraphSetRefsLive (state : SourceGraphSetState V) : Prop :=
  ∀ role node receiver, state.refs role node = some receiver → ∃ record, state.store receiver = some record

@[expose] def SourceGraphSetRefsUnique (state : SourceGraphSetState V) : Prop :=
  ∀ role node otherRole otherNode receiver,
    state.refs role node = some receiver → state.refs otherRole otherNode = some receiver → role = otherRole ∧ node = otherNode

@[expose] def SourceGraphSetStateValid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) : Prop :=
  SourceSetObjectStoreValid elementBytes hash hashWord objectValue state.store ∧ SourceGraphSetRefsLive state ∧ SourceGraphSetRefsUnique state

@[expose] def sourceSetMethodFailed (adding : Bool) : Option PythonSetMutationBranch → Bool
  | none => true
  | some .discardMissing => !adding
  | some _ => false

inductive SourceGraphSetEvent (V : Type u) where
  | birth (role : Bool) (node : V) (receiver : Nat)
  | call (role : Bool) (node : V) (request : SourceSetRequest V)

@[expose] def sourceGraphRootBirths (root : V) (predReceiver succReceiver : Nat) : List (SourceGraphSetEvent V) :=
  [.birth false root predReceiver, .birth true root succReceiver]

@[expose] def sourceGraphNodeBirths (node : V) (succReceiver predReceiver : Nat) : List (SourceGraphSetEvent V) :=
  [.birth true node succReceiver, .birth false node predReceiver]

@[expose] def sourceGraphEdgeCalls (adding : Bool) (a b : V) (bIdentity aIdentity : Nat)
    (succMalloc predMalloc : Nat → Option Nat) : List (SourceGraphSetEvent V) :=
  [.call true a ⟨adding, b, bIdentity, succMalloc⟩, .call false b ⟨adding, a, aIdentity, predMalloc⟩]

inductive SourceGraphSetStep (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    SourceGraphSetEvent V → SourceGraphSetState V → SourceGraphSetState V → Bool → Prop where
  | birth (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) : state.store receiver = none →
      SourceGraphSetStep elementBytes hash hashWord objectValue (.birth role node receiver) state (sourceGraphSetBirth state role node receiver) false
  | call (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat) (record : SourceSetObjectRecord V)
      (request : SourceSetRequest V) (before after : SourceSetStoredState V) (branch : Option PythonSetMutationBranch) (cost : SourceSetCallCost) :
      state.refs role node = some receiver → state.store receiver = some record → record.outcome = .finished before → objectValue request.identity = request.query →
      SourceSetStoredCallRun elementBytes hash hashWord request.malloc request.query request.identity request.adding before branch after cost →
      SourceGraphSetStep elementBytes hash hashWord objectValue (.call role node request) state
        (sourceGraphSetWrite state receiver (sourceSetObjectCallRecord record request before after branch cost)) (sourceSetMethodFailed request.adding branch)

omit [DecidableEq V] in
theorem sourceGraphSetRefs_fresh (state : SourceGraphSetState V) (live : SourceGraphSetRefsLive state)
    (receiver : Nat) (fresh : state.store receiver = none) (role : Bool) (node : V) : state.refs role node ≠ some receiver := by
  intro found
  obtain ⟨record, allocated⟩ := live role node receiver found
  rw [fresh] at allocated
  cases allocated

theorem sourceGraphSetBirth_live (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat)
    (live : SourceGraphSetRefsLive state) : SourceGraphSetRefsLive (sourceGraphSetBirth state role node receiver) := by
  intro otherRole otherNode other found
  by_cases same : otherRole = role ∧ otherNode = node
  · simp only [sourceGraphSetBirth, ite_eq_left same] at found
    cases found
    exact ⟨sourceSetObjectBirth, sourceSetObjectWrite_self _ _ _⟩
  · simp only [sourceGraphSetBirth, ite_eq_right same] at found
    by_cases alias : other = receiver
    · subst other
      exact ⟨sourceSetObjectBirth, sourceSetObjectWrite_self _ _ _⟩
    · obtain ⟨record, allocated⟩ := live otherRole otherNode other found
      exact ⟨record, (sourceSetObjectWrite_other state.store receiver other sourceSetObjectBirth alias).trans allocated⟩

theorem sourceGraphSetBirth_unique (state : SourceGraphSetState V) (role : Bool) (node : V) (receiver : Nat)
    (live : SourceGraphSetRefsLive state) (unique : SourceGraphSetRefsUnique state) (fresh : state.store receiver = none) :
    SourceGraphSetRefsUnique (sourceGraphSetBirth state role node receiver) := by
  intro r x s y object first second
  by_cases atFirst : r = role ∧ x = node
  · simp only [sourceGraphSetBirth, ite_eq_left atFirst] at first
    cases first
    by_cases atSecond : s = role ∧ y = node
    · exact ⟨atFirst.1.trans atSecond.1.symm, atFirst.2.trans atSecond.2.symm⟩
    · simp only [sourceGraphSetBirth, ite_eq_right atSecond] at second
      exact False.elim (sourceGraphSetRefs_fresh state live receiver fresh s y second)
  · simp only [sourceGraphSetBirth, ite_eq_right atFirst] at first
    by_cases atSecond : s = role ∧ y = node
    · simp only [sourceGraphSetBirth, ite_eq_left atSecond] at second
      cases second
      exact False.elim (sourceGraphSetRefs_fresh state live receiver fresh r x first)
    · simp only [sourceGraphSetBirth, ite_eq_right atSecond] at second
      exact unique r x s y object first second

omit [DecidableEq V] in
theorem sourceGraphSetWrite_live (state : SourceGraphSetState V) (receiver : Nat) (record : SourceSetObjectRecord V)
    (live : SourceGraphSetRefsLive state) : SourceGraphSetRefsLive (sourceGraphSetWrite state receiver record) := by
  intro role node other found
  by_cases same : other = receiver
  · subst other; exact ⟨record, sourceSetObjectWrite_self _ _ _⟩
  · obtain ⟨old, allocated⟩ := live role node other found
    exact ⟨old, (sourceSetObjectWrite_other state.store receiver other record same).trans allocated⟩

theorem sourceGraphSetStep_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {event : SourceGraphSetEvent V} {state result : SourceGraphSetState V} {failed : Bool}
    (step : SourceGraphSetStep elementBytes hash hashWord objectValue event state result failed)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue result := by
  cases step with
  | birth state role node receiver fresh =>
    exact ⟨sourceSetObjectWrite_valid _ _ _ _ _ _ _ valid.1 (sourceSetObjectBirth_valid _ _ _ _),
      sourceGraphSetBirth_live state role node receiver valid.2.1,
      sourceGraphSetBirth_unique state role node receiver valid.2.1 valid.2.2 fresh⟩
  | call state role node receiver record request before after branch cost reference found ready object call =>
    exact ⟨sourceSetObjectWrite_valid _ _ _ _ _ _ _ valid.1
      (sourceSetObjectCallRecord_valid elementBytes pointerBytes hash hashWord objectValue record request before after branch cost
        (valid.1 receiver record found) ready object call),
      sourceGraphSetWrite_live state receiver _ valid.2.1, valid.2.2⟩

inductive SourceGraphSetRun (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    List (SourceGraphSetEvent V) → SourceGraphSetState V → SourceGraphSetState V → Bool → Prop where
  | done (state : SourceGraphSetState V) : SourceGraphSetRun elementBytes hash hashWord objectValue [] state state false
  | next {event : SourceGraphSetEvent V} {events : List (SourceGraphSetEvent V)} {state middle result : SourceGraphSetState V} {failed : Bool} :
      SourceGraphSetStep elementBytes hash hashWord objectValue event state middle false →
      SourceGraphSetRun elementBytes hash hashWord objectValue events middle result failed →
      SourceGraphSetRun elementBytes hash hashWord objectValue (event :: events) state result failed
  | error {event : SourceGraphSetEvent V} {events : List (SourceGraphSetEvent V)} {state result : SourceGraphSetState V} :
      SourceGraphSetStep elementBytes hash hashWord objectValue event state result true →
      SourceGraphSetRun elementBytes hash hashWord objectValue (event :: events) state result true

theorem sourceGraphSetRun_valid (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {state result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events state result failed) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue state → SourceGraphSetStateValid elementBytes hash hashWord objectValue result := by
  induction run with
  | done => exact fun valid => valid
  | next step tail ih => intro valid; exact ih (sourceGraphSetStep_valid _ pointerBytes _ _ _ step valid)
  | error step => intro valid; exact sourceGraphSetStep_valid _ pointerBytes _ _ _ step valid

theorem sourceGraphSetEmpty_valid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue (sourceGraphSetEmpty (V := V)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro receiver record impossible; cases impossible
  · intro role node receiver impossible; cases impossible
  · intro role node otherRole otherNode receiver impossible; cases impossible

theorem sourceGraphSetRun_from_empty (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events sourceGraphSetEmpty result failed) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue result :=
  sourceGraphSetRun_valid elementBytes pointerBytes hash hashWord objectValue run (sourceGraphSetEmpty_valid _ _ _ _)

theorem sourceGraphSetRun_history (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events sourceGraphSetEmpty result failed)
    (receiver : Nat) (record : SourceSetObjectRecord V) (found : result.store receiver = some record) :
    SourceSetStoredCallsRun elementBytes hash hashWord record.requests sourceSetStoredBirth record.branches record.outcome record.costs :=
  ((sourceGraphSetRun_from_empty elementBytes pointerBytes hash hashWord objectValue run).1 receiver record found).1

theorem sourceGraphSetRun_capacity (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events sourceGraphSetEmpty result failed)
    (receiver : Nat) (record : SourceSetObjectRecord V) (found : result.store receiver = some record) :
    (sourceSetStoredReturned record.outcome).array.entries.length ≤ 8 + 8 * (pythonSetMetadataHistory record.branches).peakUsed :=
  sourceSetStoredCallsRun_birth_capacity elementBytes pointerBytes hash hashWord (sourceGraphSetRun_history _ pointerBytes _ _ _ run receiver record found)

theorem sourceGraphSetRun_succ_pred_distinct (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {events : List (SourceGraphSetEvent V)} {result : SourceGraphSetState V} {failed : Bool}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue events sourceGraphSetEmpty result failed)
    (a b : V) (succReceiver predReceiver : Nat)
    (succFound : result.refs true a = some succReceiver) (predFound : result.refs false b = some predReceiver) : succReceiver ≠ predReceiver := by
  intro same
  rw [same] at succFound
  have impossible := (sourceGraphSetRun_from_empty elementBytes pointerBytes hash hashWord objectValue run).2.2 true a false b predReceiver succFound predFound
  cases impossible.1

end LNF.Reducible
