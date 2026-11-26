module

public import LNF.Reducible.SourceGraphSetLifecycle

public section

/-! Literal post-remove callback pruning guard: a nonroot node is removed only
when both stored set lengths are zero. Dictionary deletion is succ then pred.
The b guard rereads the after-a state and short-circuits a=b. Successful release
or retained-reference provenance remains an ordinary API/lifetime input; native
DECREF/destructor/heap/dictionary exception and callback frames stay open. -/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

def sourceGraphSetUsed (state : SourceGraphSetState V) (role : Bool) (node : V) : Nat :=
  (sourceSetStoredReturned (sourceGraphSetObservedRecord state role node).outcome).metadata.used

omit [DecidableEq V] in
theorem sourceGraphSetObservedRecord_keys (state : SourceGraphSetState V) (role : Bool) (node : V) :
    sourceSetProbeKeys (sourceSetStoredReturned (sourceGraphSetObservedRecord state role node).outcome).array.entries = sourceGraphSetKeys state role node := by
  cases reference : state.refs role node with
  | none => simp [sourceGraphSetObservedRecord, sourceGraphSetKeys, reference, sourceSetObjectBirth, sourceSetStoredReturned,
      sourceSetStoredBirth, sourceSetArrayBirth, sourceSetProbeKeys, sourceSetProbeSlot, pythonSetKeys, pythonSetSlotKey]
  | some receiver =>
    cases found : state.store receiver with
    | none => simp [sourceGraphSetObservedRecord, sourceGraphSetKeys, reference, found, sourceSetObjectBirth, sourceSetStoredReturned,
        sourceSetStoredBirth, sourceSetArrayBirth, sourceSetProbeKeys, sourceSetProbeSlot, pythonSetKeys, pythonSetSlotKey]
    | some record => simp [sourceGraphSetObservedRecord, sourceGraphSetKeys, reference, found]

theorem sourceGraphSetUsed_keys (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state)
    (ready : SourceGraphSetStateReady state) (role : Bool) (node : V) : sourceGraphSetUsed state role node = (sourceGraphSetKeys state role node).length := by
  have recordValid := sourceGraphSetObservedRecord_valid elementBytes hash hashWord objectValue state valid role node
  obtain ⟨stored, finished⟩ := sourceGraphSetObservedRecord_ready state ready role node
  have matching := (recordValid.2 stored finished).1
  have counted := congrArg PythonSetMetadata.used matching
  rw [← sourceGraphSetObservedRecord_keys]
  unfold sourceGraphSetUsed
  rw [finished]
  exact counted

def sourceGraphNodePruneGuard (state : SourceGraphSetState V) (root node : V) : Bool :=
  decide (node ≠ root) && decide (sourceGraphSetUsed state false node = 0) && decide (sourceGraphSetUsed state true node = 0)

theorem sourceGraphNodePruneGuard_spec (state : SourceGraphSetState V) (root node : V) :
    sourceGraphNodePruneGuard state root node = true ↔ node ≠ root ∧ sourceGraphSetUsed state false node = 0 ∧ sourceGraphSetUsed state true node = 0 := by
  simp [sourceGraphNodePruneGuard, and_assoc]

theorem sourceGraphNodePruneGuard_empty (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (root node : V) (guard : sourceGraphNodePruneGuard state root node = true) :
    sourceGraphSetKeys state false node = [] ∧ sourceGraphSetKeys state true node = [] := by
  have fields := (sourceGraphNodePruneGuard_spec state root node).mp guard
  have predZero := fields.2.1
  have succZero := fields.2.2
  rw [sourceGraphSetUsed_keys _ _ _ _ state valid ready false node] at predZero
  rw [sourceGraphSetUsed_keys _ _ _ _ state valid ready true node] at succZero
  exact ⟨List.length_eq_zero_iff.mp predZero, List.length_eq_zero_iff.mp succZero⟩

def sourceGraphNodePruneEvents (state : SourceGraphSetState V) (root node : V) (succDrop predDrop : Bool) : List (SourceGraphLifetimeEvent V) :=
  if sourceGraphNodePruneGuard state root node then [.unbind true node succDrop, .unbind false node predDrop] else []

def sourceGraphNodePruneState (state : SourceGraphSetState V) (root node : V) (succReceiver predReceiver : Nat) (succDrop predDrop : Bool) : SourceGraphSetState V :=
  if sourceGraphNodePruneGuard state root node then
    sourceGraphSetUnbind (sourceGraphSetUnbind state true node succReceiver succDrop) false node predReceiver predDrop
  else state

theorem sourceGraphNodePrune_run (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {A : Type} (externalRefs : A → Option Nat) (state : SourceGraphSetState V) (root node : V)
    (succReceiver predReceiver : Nat) (succDrop predDrop : Bool)
    (succRef : state.refs true node = some succReceiver) (predRef : state.refs false node = some predReceiver)
    (succRelease : SourceSetReleaseProvenance externalRefs succReceiver succDrop) (predRelease : SourceSetReleaseProvenance externalRefs predReceiver predDrop) :
    SourceGraphLifetimeRun elementBytes hash hashWord objectValue externalRefs (sourceGraphNodePruneEvents state root node succDrop predDrop) state
      (sourceGraphNodePruneState state root node succReceiver predReceiver succDrop predDrop) false := by
  cases guard : sourceGraphNodePruneGuard state root node with
  | false => simpa [sourceGraphNodePruneEvents, sourceGraphNodePruneState, guard] using
      SourceGraphLifetimeRun.done (elementBytes := elementBytes) (hash := hash) (hashWord := hashWord) (objectValue := objectValue) (externalRefs := externalRefs) state
  | true =>
    have secondRef : (sourceGraphSetUnbind state true node succReceiver succDrop).refs false node = some predReceiver := by
      simp [sourceGraphSetUnbind, predRef]
    simpa [sourceGraphNodePruneEvents, sourceGraphNodePruneState, guard] using
      SourceGraphLifetimeRun.next (.unbind state true node succReceiver succDrop succRef succRelease)
        (.next (.unbind _ false node predReceiver predDrop secondRef predRelease) (.done _))

theorem sourceGraphNodePrune_missing (state : SourceGraphSetState V) (root node : V) (succReceiver predReceiver : Nat) (succDrop predDrop : Bool)
    (guard : sourceGraphNodePruneGuard state root node = true) :
    (sourceGraphNodePruneState state root node succReceiver predReceiver succDrop predDrop).refs true node = none ∧
    (sourceGraphNodePruneState state root node succReceiver predReceiver succDrop predDrop).refs false node = none := by
  simp [sourceGraphNodePruneState, sourceGraphSetUnbind, guard]

theorem sourceGraphNodePrune_root (state : SourceGraphSetState V) (root : V) (succReceiver predReceiver : Nat) (succDrop predDrop : Bool) :
    sourceGraphNodePruneState state root root succReceiver predReceiver succDrop predDrop = state := by
  simp [sourceGraphNodePruneState, sourceGraphNodePruneGuard]

theorem sourceGraphNodePrune_other (state : SourceGraphSetState V) (root node other : V) (succReceiver predReceiver : Nat) (succDrop predDrop : Bool)
    (distinct : other ≠ node) (succRef : state.refs true node = some succReceiver) (predRef : state.refs false node = some predReceiver)
    (unique : SourceGraphSetRefsUnique state) (role : Bool) :
    sourceGraphSetKeys (sourceGraphNodePruneState state root node succReceiver predReceiver succDrop predDrop) role other = sourceGraphSetKeys state role other := by
  cases guard : sourceGraphNodePruneGuard state root node with
  | false => simp [sourceGraphNodePruneState, guard]
  | true =>
    have secondRef : (sourceGraphSetUnbind state true node succReceiver succDrop).refs false node = some predReceiver := by simp [sourceGraphSetUnbind, predRef]
    have intermediateUnique : SourceGraphSetRefsUnique (sourceGraphSetUnbind state true node succReceiver succDrop) := by
      intro r x s y object first second
      by_cases atFirst : r = true ∧ x = node
      · simp [sourceGraphSetUnbind, atFirst] at first
      · rw [sourceGraphSetUnbind_refs state true r node x succReceiver succDrop atFirst] at first
        by_cases atSecond : s = true ∧ y = node
        · simp [sourceGraphSetUnbind, atSecond] at second
        · rw [sourceGraphSetUnbind_refs state true s node y succReceiver succDrop atSecond] at second
          exact unique r x s y object first second
    simp only [sourceGraphNodePruneState, guard, ite_true]
    rw [sourceGraphSetUnbind_frame _ false role node other predReceiver predDrop secondRef intermediateUnique (fun pair => distinct pair.2),
      sourceGraphSetUnbind_frame _ true role node other succReceiver succDrop succRef unique (fun pair => distinct pair.2)]

def sourceGraphSecondPruneEvents (state : SourceGraphSetState V) (root a b : V) (succDrop predDrop : Bool) : List (SourceGraphLifetimeEvent V) :=
  if a ≠ b then sourceGraphNodePruneEvents state root b succDrop predDrop else []

theorem sourceGraphSecondPrune_self_loop (state : SourceGraphSetState V) (root node : V) (succDrop predDrop : Bool) :
    sourceGraphSecondPruneEvents state root node node succDrop predDrop = [] := by simp [sourceGraphSecondPruneEvents]

theorem sourceGraphNodePrune_root_refs (state : SourceGraphSetState V) (root node : V) (succReceiver predReceiver : Nat) (succDrop predDrop : Bool) (role : Bool) :
    (sourceGraphNodePruneState state root node succReceiver predReceiver succDrop predDrop).refs role root = state.refs role root := by
  by_cases same : node = root
  · subst node; rw [sourceGraphNodePrune_root]
  · cases guard : sourceGraphNodePruneGuard state root node <;>
      simp [sourceGraphNodePruneState, sourceGraphSetUnbind, guard, Ne.symm same]

theorem sourceGraphNodePrune_keys (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (root node : V) (succReceiver predReceiver : Nat) (succDrop predDrop : Bool)
    (succRef : state.refs true node = some succReceiver) (predRef : state.refs false node = some predReceiver) (role : Bool) (other : V) :
    sourceGraphSetKeys (sourceGraphNodePruneState state root node succReceiver predReceiver succDrop predDrop) role other = sourceGraphSetKeys state role other := by
  cases guard : sourceGraphNodePruneGuard state root node with
  | false => simp [sourceGraphNodePruneState, guard]
  | true =>
    by_cases same : other = node
    · subst other
      have empty := sourceGraphNodePruneGuard_empty _ _ _ _ state valid ready root node guard
      have missing := sourceGraphNodePrune_missing state root node succReceiver predReceiver succDrop predDrop guard
      cases role with
      | false => rw [empty.1]; simp [sourceGraphSetKeys, missing.2]
      | true => rw [empty.2]; simp [sourceGraphSetKeys, missing.1]
    · exact sourceGraphNodePrune_other state root node other succReceiver predReceiver succDrop predDrop same succRef predRef valid.2.2 role

theorem sourceGraphNodePrune_adjacency (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (root node : V) (succReceiver predReceiver : Nat) (succDrop predDrop : Bool)
    (succRef : state.refs true node = some succReceiver) (predRef : state.refs false node = some predReceiver) (adjacency : SourceGraphSetAdjacency state) :
    SourceGraphSetAdjacency (sourceGraphNodePruneState state root node succReceiver predReceiver succDrop predDrop) := by
  intro a b
  rw [sourceGraphNodePrune_keys _ _ _ _ state valid ready root node succReceiver predReceiver succDrop predDrop succRef predRef true a,
    sourceGraphNodePrune_keys _ _ _ _ state valid ready root node succReceiver predReceiver succDrop predDrop succRef predRef false b]
  exact adjacency a b

end LNF.Reducible
