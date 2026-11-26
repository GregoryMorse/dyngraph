module

public import LNF.Reducible.SourceGraphSetHistory

public section

/-! Successful ordinary set/dictionary birth prefixes and complete ordered
edge-call existence, retaining either normal or error handoff. Primitive fresh
object identities are allocation provenance. Root creates pred before succ;
endpoint registration creates succ before pred, and rereads succ's dictionary
guard, so a self-loop creates only one pair. Native object/dictionary allocation
failure, callbacks, whole caller control, copy/merge/clear and pruning remain open.
-/

set_option autoImplicit false
namespace LNF.Reducible
open LNF
universe u
variable {V : Type u} [DecidableEq V]

theorem sourceGraphSetStep_call_refs (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    {state result : SourceGraphSetState V} {role : Bool} {node : V} {request : SourceSetRequest V} {failed : Bool}
    (step : SourceGraphSetStep elementBytes hash hashWord objectValue (.call role node request) state result failed) : result.refs = state.refs := by
  cases step
  rfl

theorem sourceGraphSetStep_call_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state)
    (ready : SourceGraphSetStateReady state) (role : Bool) (node : V) (receiver : Nat)
    (reference : state.refs role node = some receiver) (request : SourceSetRequest V) (object : objectValue request.identity = request.query) :
    ∃ result failed, SourceGraphSetStep elementBytes hash hashWord objectValue (.call role node request) state result failed := by
  obtain ⟨record, found⟩ := valid.2.1 role node receiver reference
  obtain ⟨before, finished⟩ := ready receiver record found
  have beforeValid := (valid.1 receiver record found).2 before finished
  obtain ⟨branch, after, cost, call⟩ := sourceSetStoredCallRun_exists elementBytes pointerBytes hash hashWord word request.malloc request.query request.identity request.adding
    before beforeValid.1 beforeValid.2.1 beforeValid.2.2.1
  exact ⟨_, _, .call state role node receiver record request before after branch cost reference found finished object call⟩

theorem sourceGraphEdgeCalls_exists (elementBytes : Nat) (pointerBytes : 8 ≤ elementBytes)
    (hash : V → Int) (hashWord : Int → Nat) (word : ∀ cached, hashWord cached < 2 ^ 64) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (valid : SourceGraphSetStateValid elementBytes hash hashWord objectValue state) (ready : SourceGraphSetStateReady state)
    (adding : Bool) (a b : V) (succReceiver predReceiver bIdentity aIdentity : Nat) (succMalloc predMalloc : Nat → Option Nat)
    (succFound : state.refs true a = some succReceiver) (predFound : state.refs false b = some predReceiver)
    (bObject : objectValue bIdentity = b) (aObject : objectValue aIdentity = a) :
    ∃ result failed, SourceGraphSetRun elementBytes hash hashWord objectValue
      (sourceGraphEdgeCalls adding a b bIdentity aIdentity succMalloc predMalloc) state result failed := by
  obtain ⟨middle, firstFailed, first⟩ := sourceGraphSetStep_call_exists elementBytes pointerBytes hash hashWord word objectValue state valid ready true a succReceiver succFound
    ⟨adding, b, bIdentity, succMalloc⟩ bObject
  cases firstFailed with
  | true => exact ⟨middle, true, .error first⟩
  | false =>
    have middleValid := sourceGraphSetStep_valid elementBytes pointerBytes hash hashWord objectValue first valid
    have middleReady := sourceGraphSetStep_ready elementBytes hash hashWord objectValue first rfl ready
    have middleRef : middle.refs false b = some predReceiver := by rw [sourceGraphSetStep_call_refs _ _ _ _ first]; exact predFound
    obtain ⟨result, secondFailed, second⟩ := sourceGraphSetStep_call_exists elementBytes pointerBytes hash hashWord word objectValue middle middleValid middleReady false b predReceiver middleRef
      ⟨adding, a, aIdentity, predMalloc⟩ aObject
    cases secondFailed with
    | true => exact ⟨result, true, .next first (.error second)⟩
    | false => exact ⟨result, false, .next first (.next second (.done result))⟩

theorem sourceGraphNodeBirths_run (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (node : V) (succReceiver predReceiver : Nat)
    (succFresh : state.store succReceiver = none) (predFresh : state.store predReceiver = none) (distinct : predReceiver ≠ succReceiver) :
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphNodeBirths node succReceiver predReceiver) state
      (sourceGraphSetBirth (sourceGraphSetBirth state true node succReceiver) false node predReceiver) false := by
  have secondFresh : (sourceGraphSetBirth state true node succReceiver).store predReceiver = none :=
    (sourceSetObjectWrite_other state.store succReceiver predReceiver sourceSetObjectBirth distinct).trans predFresh
  exact .next (.birth state true node succReceiver succFresh) (.next (.birth _ false node predReceiver secondFresh) (.done _))

theorem sourceGraphRootBirths_run (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (root : V) (predReceiver succReceiver : Nat)
    (predFresh : state.store predReceiver = none) (succFresh : state.store succReceiver = none) (distinct : succReceiver ≠ predReceiver) :
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphRootBirths root predReceiver succReceiver) state
      (sourceGraphSetBirth (sourceGraphSetBirth state false root predReceiver) true root succReceiver) false := by
  have secondFresh : (sourceGraphSetBirth state false root predReceiver).store succReceiver = none :=
    (sourceSetObjectWrite_other state.store predReceiver succReceiver sourceSetObjectBirth distinct).trans succFresh
  exact .next (.birth state false root predReceiver predFresh) (.next (.birth _ true root succReceiver secondFresh) (.done _))

def sourceGraphEnsureNodeEvents (state : SourceGraphSetState V) (node : V) (succReceiver predReceiver : Nat) : List (SourceGraphSetEvent V) :=
  if (state.refs true node).isSome then [] else sourceGraphNodeBirths node succReceiver predReceiver

def sourceGraphEnsureNodeState (state : SourceGraphSetState V) (node : V) (succReceiver predReceiver : Nat) : SourceGraphSetState V :=
  if (state.refs true node).isSome then state else sourceGraphSetBirth (sourceGraphSetBirth state true node succReceiver) false node predReceiver

theorem sourceGraphEnsureNode_run (elementBytes : Nat) (hash : V → Int) (hashWord : Int → Nat) (objectValue : Nat → V)
    (state : SourceGraphSetState V) (node : V) (succReceiver predReceiver : Nat)
    (succFresh : state.store succReceiver = none) (predFresh : state.store predReceiver = none) (distinct : predReceiver ≠ succReceiver) :
    SourceGraphSetRun elementBytes hash hashWord objectValue (sourceGraphEnsureNodeEvents state node succReceiver predReceiver) state
      (sourceGraphEnsureNodeState state node succReceiver predReceiver) false := by
  cases reference : state.refs true node with
  | none => simpa [sourceGraphEnsureNodeEvents, sourceGraphEnsureNodeState, reference] using
      sourceGraphNodeBirths_run elementBytes hash hashWord objectValue state node succReceiver predReceiver succFresh predFresh distinct
  | some receiver => simpa [sourceGraphEnsureNodeEvents, sourceGraphEnsureNodeState, reference] using
      SourceGraphSetRun.done (elementBytes := elementBytes) (hash := hash) (hashWord := hashWord) (objectValue := objectValue) state

theorem sourceGraphEnsureNode_present (state : SourceGraphSetState V) (node : V) (succReceiver predReceiver : Nat) :
    ((sourceGraphEnsureNodeState state node succReceiver predReceiver).refs true node).isSome = true := by
  cases reference : state.refs true node <;> simp [sourceGraphEnsureNodeState, sourceGraphSetBirth, reference]

theorem sourceGraphEnsureNode_self_loop (state : SourceGraphSetState V) (node : V) (succReceiver predReceiver nextSucc nextPred : Nat) :
    sourceGraphEnsureNodeEvents (sourceGraphEnsureNodeState state node succReceiver predReceiver) node nextSucc nextPred = [] := by
  simp [sourceGraphEnsureNodeEvents, sourceGraphEnsureNode_present]

end LNF.Reducible
