module

import LNF.Reducible.SourceOfflineDsuConstructor
public import LNF.Reducible.SourceUfLinkRestore
import LNF.Reducible.SourceDfsRestoreComprehension

public section

/-! Fresh DSU construction and the literal makeSet dictionary insertion.
    Existing-object equality follows allocation freshness and native writes.
    The forest itself changes; full registration/caller rollback is separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceOfflineDsuItemRun_existingFrame {before after : OwnedHeap}
    {key : Int} {item : Nat} (run : SourceOfflineDsuItemRun key item before after) :
    ExistingObjectFrame before.heap after.heap := by
  cases run with
  | item allocate value parent rank =>
    intro address object typed
    have different : address ≠ item := by
      intro same
      subst address
      rw [allocateOwned_fresh allocate] at typed
      cases typed
    exact (ufAttributeAssign_other different rank).trans
      ((ufAttributeAssign_other different parent).trans
        ((ufAttributeAssign_other different value).trans
          (allocateOwned_existingObjects allocate _ _ typed)))

inductive SourceUfMakeSetRun (self : Nat) (key : Int)
    (before : OwnedHeap) : OwnedHeap → Prop where
  | present {forest : Nat} {entries : Int → Option Value} {order : List Int}
      (forestRead : sourceOfflineDsuForest before.heap self = some forest)
      (typed : before.heap forest = some (.dictionary entries order))
      (guard : entries key ≠ none) : SourceUfMakeSetRun self key before before
  | insert {item forest : Nat} {made : OwnedHeap} {written : Heap}
      (beforeRead : sourceOfflineDsuForest before.heap self = some forest)
      (absent : ∃ entries order, before.heap forest = some (.dictionary entries order) ∧ entries key = none)
      (makeItem : SourceOfflineDsuItemRun key item before made)
      (forestRead : sourceOfflineDsuForest made.heap self = some forest)
      (write : dictionaryWrite made.heap (.reference forest) key (.reference item) = some written) :
      SourceUfMakeSetRun self key before ⟨written, made.owners⟩

theorem sourceUfMakeSetRun_existingFrame {before after : OwnedHeap}
    {self address : Nat} {key : Int} {object : Object}
    (typed : before.heap address = some object)
    (notForest : sourceOfflineDsuForest before.heap self ≠ some address)
    (run : SourceUfMakeSetRun self key before after) :
    after.heap address = before.heap address := by
  cases run with
  | present => rfl
  | @insert item forest made written beforeRead absent makeItem forestRead write =>
    have frame := sourceOfflineDsuItemRun_existingFrame makeItem
    have separate : address ≠ forest := by
      intro same
      apply notForest
      simpa [same] using beforeRead
    exact (dictionaryWrite_addressFrame write separate).trans (frame _ _ typed)

end LNF.Reducible.DfsD3
