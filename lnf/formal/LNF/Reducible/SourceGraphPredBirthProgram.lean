module

public import LNF.Reducible.SourceGraphPredAddProgram

public section

/-! The pred = {x: set() for x in succ} prefix. Dictionary key order is an
ordinary physical enumeration, and fresh receiver identities are successful
allocation provenance. The loop constructs actual empty incoming objects in
that order. It neither supplies final tables nor mutates any outgoing receiver.
Native object/dictionary allocation failure and heap/refcount costs remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

@[expose] def sourceGraphPredDictionaryInit (state : SourceGraphSetState V) : SourceGraphSetState V :=
  ⟨fun role node => if role then state.refs true node else none, state.store⟩

theorem sourceGraphPredDictionaryInit_valid (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) :
    SourceGraphSetStateValid elementBytes hash hashWord objectValue (sourceGraphPredDictionaryInit state) := by
  refine ⟨valid.1, ?_, ?_⟩
  · intro role node receiver found
    cases role with
    | false => cases found
    | true => exact valid.2.1 true node receiver found
  · intro role node otherRole otherNode receiver first second
    cases role with
    | false => cases first
    | true =>
      cases otherRole with
      | false => cases second
      | true => exact valid.2.2 true node true otherNode receiver first second

omit [DecidableEq V] in
theorem sourceGraphPredDictionaryInit_ready (state : SourceGraphSetState V) (ready : SourceGraphSetStateReady state) :
    SourceGraphSetStateReady (sourceGraphPredDictionaryInit state) := ready

omit [DecidableEq V] in
theorem sourceGraphPredDictionaryInit_keys (state : SourceGraphSetState V) (node : V) :
    sourceGraphSetKeys (sourceGraphPredDictionaryInit state) false node = [] ∧
    sourceGraphSetKeys (sourceGraphPredDictionaryInit state) true node = sourceGraphSetKeys state true node := by
  simp [sourceGraphSetKeys, sourceGraphPredDictionaryInit]

theorem sourceGraphSetBirth_observed (state : SourceGraphSetState V) (role otherRole : Bool) (node otherNode : V) (receiver : Nat)
    (live : SourceGraphSetRefsLive state) (fresh : state.store receiver = none) :
    sourceGraphSetObservedRecord (sourceGraphSetBirth state role node receiver) otherRole otherNode =
      if otherRole = role ∧ otherNode = node then sourceSetObjectBirth else sourceGraphSetObservedRecord state otherRole otherNode := by
  by_cases atBirth : otherRole = role ∧ otherNode = node
  · simp [sourceGraphSetObservedRecord, sourceGraphSetBirth, sourceSetObjectWrite, atBirth]
  · cases reference : state.refs otherRole otherNode with
    | none => simp [sourceGraphSetObservedRecord, sourceGraphSetBirth, atBirth, reference]
    | some other =>
      have distinct : other ≠ receiver := by
        intro same
        subst other
        exact sourceGraphSetRefs_fresh state live receiver fresh otherRole otherNode reference
      simp [sourceGraphSetObservedRecord, sourceGraphSetBirth, sourceSetObjectWrite, atBirth, reference, distinct]

@[expose] def sourceGraphPredBirthEvents (vertices : List V) (receivers : V → Nat) : List (SourceGraphSetEvent V) :=
  vertices.map fun node => .birth false node (receivers node)

@[expose] def sourceGraphPredBirthState (receivers : V → Nat) : List V → SourceGraphSetState V → SourceGraphSetState V
  | [], state => state
  | node :: rest, state => sourceGraphPredBirthState receivers rest (sourceGraphSetBirth state false node (receivers node))

theorem sourceGraphPredBirthRun_exists (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (vertices : List V) (receivers : V → Nat) (unique : vertices.Nodup)
    (distinct : ∀ a b, a ∈ vertices → b ∈ vertices → receivers a = receivers b → a = b)
    (state : SourceGraphSetState V) (fresh : ∀ node, node ∈ vertices → state.store (receivers node) = none) :
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredBirthEvents vertices receivers) state (sourceGraphPredBirthState receivers vertices state) false := by
  induction vertices generalizing state with
  | nil => exact .done state
  | cons node rest ih =>
    have headFresh := fresh node List.mem_cons_self
    have restUnique := (List.nodup_cons.mp unique).2
    have restDistinct : ∀ a b, a ∈ rest → b ∈ rest → receivers a = receivers b → a = b := by
      intro a b aIn bIn same
      exact distinct a b (List.mem_cons_of_mem node aIn) (List.mem_cons_of_mem node bIn) same
    have restFresh : ∀ later, later ∈ rest → (sourceGraphSetBirth state false node (receivers node)).store (receivers later) = none := by
      intro later laterIn
      have ids : receivers later ≠ receivers node := by
        intro same
        have nodes := distinct later node (List.mem_cons_of_mem node laterIn) List.mem_cons_self same
        subst later
        exact (List.nodup_cons.mp unique).1 laterIn
      exact (sourceSetObjectWrite_other state.store (receivers node) (receivers later) sourceSetObjectBirth ids).trans
        (fresh later (List.mem_cons_of_mem node laterIn))
    exact .next (.birth state false node (receivers node) headFresh) (ih restUnique restDistinct _ restFresh)

theorem sourceGraphPredBirthState_refs (vertices : List V) (receivers : V → Nat) (state : SourceGraphSetState V) (role : Bool) (node : V) :
    (sourceGraphPredBirthState receivers vertices state).refs role node =
      if role = false ∧ node ∈ vertices then some (receivers node) else state.refs role node := by
  induction vertices generalizing state with
  | nil => simp [sourceGraphPredBirthState]
  | cons head rest ih =>
    rw [sourceGraphPredBirthState, ih]
    by_cases sameRole : role = false <;> by_cases sameNode : node = head <;>
      simp [sourceGraphSetBirth, sameRole, sameNode]

theorem sourceGraphPredBirthRun_observed (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers : V → Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredBirthEvents vertices receivers) state result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (role : Bool) (node : V) :
    sourceGraphSetObservedRecord result role node =
      if role = false ∧ node ∈ vertices then sourceSetObjectBirth else sourceGraphSetObservedRecord state role node := by
  induction vertices generalizing state result with
  | nil => cases run with | done => simp
  | cons head rest ih =>
    cases run with
    | next first tail =>
      have middleValid := sourceGraphSetStep_valid _ pointerBytes _ _ _ first valid
      rw [ih tail middleValid]
      cases first with
      | birth state roleBorn nodeBorn receiver fresh =>
        rw [sourceGraphSetBirth_observed state false role head node (receivers head) valid.2.1 fresh]
        by_cases sameRole : role = false <;> by_cases sameNode : node = head <;>
          simp [sameRole, sameNode]

theorem sourceGraphPredBirthRun_empty (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V) (vertices : List V) (receivers : V → Nat)
    {state result : SourceGraphSetState V}
    (run : SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphPredBirthEvents vertices receivers) (sourceGraphPredDictionaryInit state) result false)
    (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (node : V) : sourceGraphSetKeys result false node = [] := by
  rw [← sourceGraphSetObservedRecord_keys result false node,
    sourceGraphPredBirthRun_observed _ pointerBytes _ _ _ vertices receivers run (sourceGraphPredDictionaryInit_valid _ _ _ _ state valid) false node]
  by_cases registered : node ∈ vertices
  · simp [registered, sourceSetObjectBirth, sourceSetStoredReturned, sourceSetStoredBirth, sourceSetArrayBirth,
      sourceSetProbeKeys, sourceSetProbeSlot, pythonSetKeys, pythonSetSlotKey]
  · simp only [eq_self, true_and, ite_eq_right registered]
    rw [sourceGraphSetObservedRecord_keys]
    exact (sourceGraphPredDictionaryInit_keys state node).1

end LNF.Reducible
