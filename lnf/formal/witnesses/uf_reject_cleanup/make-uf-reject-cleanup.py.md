import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s='''import LNF.Reducible.SourceUfHelperNormalizedRows

/-! Prepared reject() prefix in fixed-vertex scope: independent conditional
    successor/predecessor discards, then the empty newly_added deletion loop.
    The recorded had_succ/had_pred booleans are parameters, not assumed false.
    Their earlier chronological membership binding remains a separate obligation.
    Restoration follows this prefix; no unchanged heap/graph premise is used. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfRejectDiscardRun (dictionary : Nat) (key value : Int) :
    Bool → OwnedHeap → OwnedHeap → Prop where
  | skip (state : OwnedHeap) : SourceUfRejectDiscardRun dictionary key value true state state
  | discard {before : OwnedHeap} {after : Heap} {receiver : Value}
      (read : readSubscript before.heap (.reference dictionary) (.integer key) = some receiver)
      (call : SourceNativeGraphSetRun .discard before.heap receiver value after) :
      SourceUfRejectDiscardRun dictionary key value false before ⟨after,before.owners⟩

inductive SourceUfRejectGraphCleanupRun (succ pred : Nat) (x y : Int)
    (hadSucc hadPred : Bool) (before : OwnedHeap) : OwnedHeap → Prop where
  | cleanup {middle after : OwnedHeap}
      (successor : SourceUfRejectDiscardRun succ x y hadSucc before middle)
      (predecessor : SourceUfRejectDiscardRun pred y x hadPred middle after) :
      SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after

private theorem discard_frames {before after : OwnedHeap} {dictionary : Nat} {key value : Int} {had : Bool}
    (run : SourceUfRejectDiscardRun dictionary key value had before after) :
    after.owners = before.owners ∧ NonSetHeapFrame before.heap after.heap := by
  cases run with
  | skip => exact ⟨rfl,fun _ _ _ _ => rfl⟩
  | discard read call => exact ⟨rfl,sourceNativeGraphSetRun_nonSetFrame call⟩

private theorem discard_storage {before after : OwnedHeap} {tree children intervals reverse succ pred dictionary : Nat}
    {key value : Int} {had : Bool}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (selected : dictionary = succ ∨ dictionary = pred)
    (run : SourceUfRejectDiscardRun dictionary key value had before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SnapshotPayloadFrame before after := by
  cases run with
  | skip => exact ⟨storage,fun _ _ _ _ => ⟨rfl,rfl⟩⟩
  | discard read call =>
    have current : MaintainedBackendStorage before tree children intervals reverse dictionary := by
      rcases selected with same | same
      · subst dictionary; exact callerGraphStorage_successors storage
      · subst dictionary; exact callerGraphStorage_predecessors storage
    have mutation : SourceGraphMutationRun dictionary before _ := .successor read call
    exact ⟨callerGraphStorage_mutation storage selected mutation,
      sourceGraphMutation_snapshotFrame current.core.live current.graph mutation⟩

theorem sourceUfRejectGraphCleanup_frames {before after : OwnedHeap} {succ pred : Nat} {x y : Int}
    {hadSucc hadPred : Bool}
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    after.owners = before.owners ∧ NonSetHeapFrame before.heap after.heap := by
  cases run with
  | cleanup successor predecessor =>
    have first := discard_frames successor
    have second := discard_frames predecessor
    exact ⟨second.1.trans first.1,fun address object typed nonSet =>
      (second.2 _ _ ((first.2 _ _ typed nonSet).trans typed) nonSet).trans
        (first.2 _ _ typed nonSet)⟩

theorem sourceUfRejectGraphCleanup_storage {before after : OwnedHeap}
    {tree children intervals reverse succ pred : Nat} {x y : Int} {hadSucc hadPred : Bool}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    CallerGraphStorage after tree children intervals reverse succ pred ∧ SnapshotPayloadFrame before after := by
  cases run with
  | cleanup successor predecessor =>
    have first := discard_storage storage (Or.inl rfl) successor
    have second := discard_storage first.1 (Or.inr rfl) predecessor
    exact ⟨second.1,snapshotPayloadFrame_trans first.2 second.2⟩

theorem sourceUfRejectGraphCleanup_savedInputs {before after : OwnedHeap}
    {tree children intervals reverse succ pred : Nat} {x y : Int} {hadSucc hadPred : Bool}
    {saved : UfInsertionSaved} {data : UfInsertionPayload} {links : List UfSavedLink} {tupleValues : List Value}
    (storage : CallerGraphStorage before tree children intervals reverse succ pred)
    (memory : UfInsertionSavedMemory before saved)
    (outer : UfInsertionOuterSavedMemory before saved links)
    (contents : UfInsertionPayloadContents before.heap saved data)
    (tupleOwner : before.owners saved.dfsTuple = some (.privateStorage 32))
    (tuple : before.heap saved.tuple = some (.array tupleValues))
    (list : before.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))))
    (rows : UfSavedLinksContents before.heap links)
    (run : SourceUfRejectGraphCleanupRun succ pred x y hadSucc hadPred before after) :
    UfInsertionSavedMemory after saved ∧ UfInsertionOuterSavedMemory after saved links ∧
    UfInsertionPayloadContents after.heap saved data ∧
    after.owners saved.dfsTuple = some (.privateStorage 32) ∧
    after.heap saved.tuple = some (.array tupleValues) ∧
    after.heap saved.linksList = some (.array (links.map (fun link => .reference link.row))) ∧
    UfSavedLinksContents after.heap links := by
  have frames := sourceUfRejectGraphCleanup_frames run
  have payload := (sourceUfRejectGraphCleanup_storage storage run).2
  have owners : ∀ address role, before.owners address = some role → after.owners address = some role := by
    intro address role owned
    rw [frames.1]
    exact owned
  have finalOuter : UfInsertionOuterSavedMemory after saved links :=
    ⟨owners _ _ outer.forest,owners _ _ outer.linksOwned,(fun link member => owners _ _ (outer.rows link member)),
      owners _ _ outer.parents,owners _ _ outer.types,owners _ _ outer.counts,owners _ _ outer.tuple⟩
  have native : UfInsertionPayloadContents after.heap saved data :=
    ⟨snapshotContents_payloadFrame memory.dfs contents.dfs payload,
      (frames.2 _ _ contents.dfsTuple trivial).trans contents.dfsTuple,
      (frames.2 _ _ contents.children trivial).trans contents.children,
      (frames.2 _ _ contents.intervals trivial).trans contents.intervals,
      (frames.2 _ _ contents.forest trivial).trans contents.forest,
      (frames.2 _ _ contents.parents trivial).trans contents.parents,
      (frames.2 _ _ contents.types trivial).trans contents.types,
      (frames.2 _ _ contents.counts trivial).trans contents.counts⟩
  exact ⟨ufInsertionSavedMemory_payloadFrame memory payload,finalOuter,native,owners _ _ tupleOwner,
    (frames.2 _ _ tuple trivial).trans tuple,(frames.2 _ _ list trivial).trans list,
    fun link member => (frames.2 _ _ (rows link member) trivial).trans (rows link member)⟩

end LNF.Reducible.DfsD3
'''
Path('lnf/formal/LNF/Reducible/SourceUfRejectGraphCleanup.lean').write_text(s)
