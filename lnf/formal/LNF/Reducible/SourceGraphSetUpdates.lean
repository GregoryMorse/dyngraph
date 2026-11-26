module

public import LNF.Reducible.SourceGraphSetObjects

public section

/-! Logical adjacency is derived from the SAME two source-ordered set receivers,
including self-loops and repeated adds. Normal remove excludes KeyError through
the literal method wrapper, not by treating missing discard as successful remove.
These are callback-handoff prefixes; later isolated-node pruning, callback heap
effects, copies, transactions and machine costs remain separate obligations. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceGraphSetKeys (state : SourceGraphSetState V) (role : Bool) (node : V) : List V :=
  match state.refs role node with
  | none => []
  | some receiver => match state.store receiver with
    | none => []
    | some record => sourceSetProbeKeys (sourceSetStoredReturned record.outcome).array.entries

theorem sourceGraphSetKeys_receiver (state : SourceGraphSetState V) (role : Bool) (node : V)
    (receiver : Nat) (record : SourceSetObjectRecord V)
    (reference : state.refs role node = some receiver) (found : state.store receiver = some record) :
    sourceGraphSetKeys state role node = sourceSetProbeKeys (sourceSetStoredReturned record.outcome).array.entries := by
  simp [sourceGraphSetKeys, reference, found]

theorem sourceGraphSetKeys_write (state : SourceGraphSetState V) (role : Bool) (node : V)
    (receiver : Nat) (record : SourceSetObjectRecord V) (reference : state.refs role node = some receiver) :
    sourceGraphSetKeys (sourceGraphSetWrite state receiver record) role node = sourceSetProbeKeys (sourceSetStoredReturned record.outcome).array.entries := by
  simp [sourceGraphSetKeys, sourceGraphSetWrite, reference, sourceSetObjectWrite]

theorem sourceGraphSetKeys_write_frame (state : SourceGraphSetState V) (role : Bool) (node : V)
    (receiver : Nat) (record : SourceSetObjectRecord V)
    (different : ∀ other, state.refs role node = some other → other ≠ receiver) :
    sourceGraphSetKeys (sourceGraphSetWrite state receiver record) role node = sourceGraphSetKeys state role node := by
  cases reference : state.refs role node with
  | none => simp [sourceGraphSetKeys, sourceGraphSetWrite, reference]
  | some other => simp [sourceGraphSetKeys, sourceGraphSetWrite, reference, sourceSetObjectWrite, different other reference]

theorem sourceGraphSetStep_call_frame (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {state result : SourceGraphSetState V} {role : Bool} {node : V} {request : SourceSetRequest V} {failed : Bool}
    (step : SourceGraphSetStep elementBytes hash hashWord objectValue (.call role node request) state result failed)
    (unique : SourceGraphSetRefsUnique state) (otherRole : Bool) (otherNode : V) (distinct : (otherRole, otherNode) ≠ (role, node)) :
    sourceGraphSetKeys result otherRole otherNode = sourceGraphSetKeys state otherRole otherNode := by
  cases step with
  | call state role node receiver record request before after branch cost reference found ready object call =>
    apply sourceGraphSetKeys_write_frame
    intro other otherRef same
    subst other
    have equality := unique otherRole otherNode role node receiver otherRef reference
    exact distinct (Prod.ext equality.1 equality.2)

theorem sourceGraphSetStep_call_membership (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {state result : SourceGraphSetState V} {role : Bool} {node : V} {request : SourceSetRequest V} {failed : Bool}
    (step : SourceGraphSetStep elementBytes hash hashWord objectValue (.call role node request) state result failed)
    (ok : failed = false) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (key : V) :
    key ∈ sourceGraphSetKeys result role node ↔
      if request.adding then key = request.query ∨ key ∈ sourceGraphSetKeys state role node else key ∈ sourceGraphSetKeys state role node ∧ key ≠ request.query := by
  cases step with
  | call state role node receiver record request before after branch cost reference found ready object call =>
    cases branch with
    | none => cases ok
    | some tag =>
      have beforeValid := (valid.1 receiver record found).2 before ready
      have old := sourceGraphSetKeys_receiver state role node receiver record reference found
      rw [ready] at old
      have newKeys := sourceGraphSetKeys_write state role node receiver (sourceSetObjectCallRecord record request before after (some tag) cost) reference
      rw [newKeys, old]
      simpa only [sourceSetObjectCallRecord, sourceSetStoredReturned] using sourceSetStoredCallRun_membership elementBytes hash hashWord request.malloc request.query request.identity objectValue object call
        beforeValid.1 beforeValid.2.1 beforeValid.2.2.2 key

theorem sourceGraphSetStep_remove_found (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat)
    (malloc : Nat → Option Nat) (query : V) (identity : Nat)
    {before after : SourceSetStoredState V} {branch : Option PythonSetMutationBranch} {cost : SourceSetCallCost}
    (call : SourceSetStoredCallRun elementBytes hash hashWord malloc query identity false before branch after cost)
    (ok : sourceSetMethodFailed false branch = false) : branch = some .discardFound := by
  cases call with
  | discardMissing => cases ok
  | discardFound => rfl

theorem sourceGraphEdgeCalls_steps (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (adding : Bool) (a b : V) (bIdentity aIdentity : Nat) (succMalloc predMalloc : Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphEdgeCalls adding a b bIdentity aIdentity succMalloc predMalloc) state result false) :
    ∃ middle,
      SourceGraphSetStep elementBytes hash hashWord objectValue (.call true a ⟨adding, b, bIdentity, succMalloc⟩) state middle false ∧
      SourceGraphSetStep elementBytes hash hashWord objectValue (.call false b ⟨adding, a, aIdentity, predMalloc⟩) middle result false := by
  cases run with
  | next first tail =>
    cases tail with
    | next second tail =>
      cases tail with
      | done => exact ⟨_, first, second⟩

theorem sourceGraphEdgeCalls_incoming (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (adding : Bool) (a b : V) (bIdentity aIdentity : Nat) (succMalloc predMalloc : Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphEdgeCalls adding a b bIdentity aIdentity succMalloc predMalloc) state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node key : V) :
    key ∈ sourceGraphSetKeys result false node ↔
      if node = b then
        if adding then key = a ∨ key ∈ sourceGraphSetKeys state false node else key ∈ sourceGraphSetKeys state false node ∧ key ≠ a
      else key ∈ sourceGraphSetKeys state false node := by
  obtain ⟨middle, first, second⟩ := sourceGraphEdgeCalls_steps elementBytes hash hashWord objectValue adding a b bIdentity aIdentity succMalloc predMalloc run
  have middleValid := sourceGraphSetStep_valid elementBytes pointerBytes hash hashWord objectValue first valid
  have firstFrame := sourceGraphSetStep_call_frame elementBytes hash hashWord objectValue first valid.2.2 false node (by intro impossible; cases congrArg Prod.fst impossible)
  by_cases same : node = b
  · subst node
    have membership := sourceGraphSetStep_call_membership elementBytes hash hashWord objectValue second rfl middleValid key
    simpa [firstFrame] using membership
  · have secondFrame := sourceGraphSetStep_call_frame elementBytes hash hashWord objectValue second middleValid.2.2 false node
      (by intro impossible; exact same (congrArg Prod.snd impossible))
    rw [secondFrame, firstFrame, ite_eq_right same]

theorem sourceGraphEdgeCalls_outgoing (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (adding : Bool) (a b : V) (bIdentity aIdentity : Nat) (succMalloc predMalloc : Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphEdgeCalls adding a b bIdentity aIdentity succMalloc predMalloc) state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node key : V) :
    key ∈ sourceGraphSetKeys result true node ↔
      if node = a then
        if adding then key = b ∨ key ∈ sourceGraphSetKeys state true node else key ∈ sourceGraphSetKeys state true node ∧ key ≠ b
      else key ∈ sourceGraphSetKeys state true node := by
  obtain ⟨middle, first, second⟩ := sourceGraphEdgeCalls_steps elementBytes hash hashWord objectValue adding a b bIdentity aIdentity succMalloc predMalloc run
  have middleValid := sourceGraphSetStep_valid elementBytes pointerBytes hash hashWord objectValue first valid
  have secondFrame := sourceGraphSetStep_call_frame elementBytes hash hashWord objectValue second middleValid.2.2 true node (by intro impossible; cases congrArg Prod.fst impossible)
  rw [secondFrame]
  by_cases same : node = a
  · subst node
    have membership := sourceGraphSetStep_call_membership elementBytes hash hashWord objectValue first rfl valid key
    simpa using membership
  · have firstFrame := sourceGraphSetStep_call_frame elementBytes hash hashWord objectValue first valid.2.2 true node
      (by intro impossible; exact same (congrArg Prod.snd impossible))
    rw [firstFrame, ite_eq_right same]

@[expose] def SourceGraphSetAdjacency (state : SourceGraphSetState V) : Prop :=
  ∀ a b, b ∈ sourceGraphSetKeys state true a ↔ a ∈ sourceGraphSetKeys state false b

theorem sourceGraphEdgeCalls_adjacency (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (adding : Bool) (a b : V) (bIdentity aIdentity : Nat) (succMalloc predMalloc : Nat → Option Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphEdgeCalls adding a b bIdentity aIdentity succMalloc predMalloc) state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (adjacency : SourceGraphSetAdjacency state) :
    SourceGraphSetAdjacency result := by
  intro x y
  rw [sourceGraphEdgeCalls_outgoing elementBytes pointerBytes hash hashWord objectValue adding a b bIdentity aIdentity succMalloc predMalloc run valid x y,
    sourceGraphEdgeCalls_incoming elementBytes pointerBytes hash hashWord objectValue adding a b bIdentity aIdentity succMalloc predMalloc run valid y x]
  cases adding <;> by_cases xa : x = a <;> by_cases yb : y = b <;>
    simp [xa, yb, eq_comm] <;> exact adjacency _ _

end LNF.Reducible
