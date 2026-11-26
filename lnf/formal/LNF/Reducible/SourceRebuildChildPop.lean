module

public import LNF.Reducible.SourceRebuildTupleContinuation

public section

/-! Pop/unpack and fresh child preparation from the actual two-push continuation.
    This binds a while head, without asserting its whole traversal result. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildPrepare_noneTime {before after : OwnedHeap}
    {intervals reverse graph allsources visited : Nat} {order : Option Nat}
    {node time nextTime : Int} {cursor : Value}
    (run : SourceRebuildPrepareRun intervals reverse graph allsources visited order node time .none
      before cursor nextTime after) : nextTime = time + 1 := by
  cases run with
  | fresh => rfl
  | resume initialized => exact False.elim (initialized rfl)

theorem sourceRebuildParentChildPush_popChild {before middle after : OwnedHeap}
    {stack : Nat} {parent child node : Int} {pre tuple observedPre : Value} {popped : Heap}
    (empty : before.heap stack = some (.array []))
    (parentPush : SourceRebuildTuplePushRun stack parent pre before middle)
    (childPush : SourceRebuildTuplePushRun stack child .none middle after)
    (pop : arrayPopLast after.heap (.reference stack) = some (tuple,popped))
    (nodeRead : readSubscript popped tuple (.integer 0) = some (.integer node))
    (preRead : readSubscript popped tuple (.integer 1) = some observedPre) :
    node = child ∧ observedPre = .none ∧ ∃ parentTuple,
      popped parentTuple = some (.array [.integer parent,pre]) ∧
      popped stack = some (.array [.reference parentTuple]) := by
  obtain ⟨parentTuple,childTuple,parentSeparate,childSeparate,parentRead,childRead,stackRead⟩ :=
    sourceRebuildParentChildPush_contents empty parentPush childPush
  have popResult : tuple = .reference childTuple ∧
      popped = replaceObject after.heap stack (.array [.reference parentTuple]) := by
    simpa [arrayPopLast,stackRead] using pop.symm
  rcases popResult with ⟨rfl,rfl⟩
  have childFrame := replaceObject_other after.heap stack childTuple
    (.array [.reference parentTuple]) childSeparate
  have parentFrame := replaceObject_other after.heap stack parentTuple
    (.array [.reference parentTuple]) parentSeparate
  have nodeSame : child = node := by simpa [readSubscript,childFrame,childRead] using nodeRead
  have preSame : Value.none = observedPre := by simpa [readSubscript,childFrame,childRead] using preRead
  exact ⟨nodeSame.symm,preSame.symm,parentTuple,parentFrame.trans parentRead,
    replaceObject_at _ _ _⟩

theorem sourceRebuildParentChildPush_popDictionary {before middle after : OwnedHeap}
    {stack address : Nat} {parent child : Int} {pre tuple : Value} {popped : Heap}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (parentPush : SourceRebuildTuplePushRun stack parent pre before middle)
    (childPush : SourceRebuildTuplePushRun stack child .none middle after)
    (pop : arrayPopLast after.heap (.reference stack) = some (tuple,popped)) :
    popped address = some (.dictionary entries order) ∧
      ∀ key, readSubscript popped (.reference address) (.integer key) = entries key := by
  have middleRead := sourceRebuildTuplePush_dictionaryFrame typed parentPush
  have afterRead := sourceRebuildTuplePush_dictionaryFrame middleRead childPush
  have poppedRead := (arrayMutation_dictionary _ _ (rebuildArrayPop_mutation pop)
    address entries order afterRead).trans afterRead
  exact ⟨poppedRead,by intro key; simp [readSubscript,poppedRead]⟩

theorem sourceRebuildParentChildPush_whileChild {before middle pushed after : OwnedHeap}
    {tree children intervals reverse graph allsources stack visited : Nat}
    {order : Option Nat} {parent child time finalTime : Int} {pre : Value}
    (empty : before.heap stack = some (.array []))
    (parentPush : SourceRebuildTuplePushRun stack parent pre before middle)
    (childPush : SourceRebuildTuplePushRun stack child .none middle pushed)
    (loop : SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
      time pushed finalTime after) :
    ∃ (popped : Heap) (prepared iterated : OwnedHeap) (cursor : Value)
      (parentTuple : Nat) (nextTime : Int),
      popped parentTuple = some (.array [.integer parent,pre]) ∧
      popped stack = some (.array [.reference parentTuple]) ∧
      SourceRebuildPrepareRun intervals reverse graph allsources visited order child time .none
        ⟨popped,pushed.owners⟩ cursor (time + 1) prepared ∧
      SourceRebuildScanRun tree children intervals reverse graph stack visited order child (time + 1)
        cursor 0 prepared nextTime iterated ∧
      SourceRebuildWhileRun tree children intervals reverse graph allsources stack visited order
        nextTime iterated finalTime after := by
  cases loop with
  | done guard =>
    obtain ⟨parentTuple,childTuple,parentSeparate,childSeparate,parentRead,childRead,stackRead⟩ :=
      sourceRebuildParentChildPush_contents empty parentPush childPush
    simp [sourceArrayLength,stackRead] at guard
  | step length notEmpty pop nodeRead preRead prepare scan tail =>
    obtain ⟨nodeSame,preNone,parentTuple,parentRead,stackRead⟩ :=
      sourceRebuildParentChildPush_popChild empty parentPush childPush pop nodeRead preRead
    subst_vars
    have clock := sourceRebuildPrepare_noneTime prepare
    subst_vars
    exact ⟨_,_,_,_,parentTuple,_,parentRead,stackRead,prepare,scan,tail⟩

end LNF.Reducible.DfsD3
