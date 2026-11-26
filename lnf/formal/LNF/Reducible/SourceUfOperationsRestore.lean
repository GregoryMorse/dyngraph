module

public import LNF.Reducible.SourceUfLinkRestoreBinding

public section

/-! General saved-link restoration through finite actual find/ordered-union
    operations. This is a normal-execution dependency, not whole caller rollback
    or an existence/termination theorem. Dictionary coverage is BEFORE data. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfDsuFind_arrayFrame {before after : OwnedHeap} {self address : Nat}
    {key value : Int} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceOfflineDsuFindRun self key before value after) :
    after.heap address = before.heap address := by
  cases run with
  | find lookup internal valueRead => exact sourceUfDsuFindInternal_arrayFrame typed internal

theorem sourceUfDsuOrderedLink_arrayFrame {before after : OwnedHeap} {root1 root2 address : Nat}
    {values : List Value} (typed : before.heap address = some (.array values))
    (run : SourceOfflineDsuOrderedLinkRun root1 root2 before after) :
    after.heap address = before.heap address := by
  cases run with
  | same guard => rfl
  | different guard parent rank1Read rank2Read ranks => exact ufAttributeAssign_arrayFrame typed parent
  | equal guard parent rank1Read rank2Read ranks increment =>
    have first := ufAttributeAssign_arrayFrame typed parent
    exact (ufAttributeAssign_arrayFrame (first.trans typed) increment).trans first

theorem sourceUfDsuOrderedUnion_arrayFrame {before after : OwnedHeap} {self address : Nat}
    {key1 key2 : Int} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceOfflineDsuOrderedUnionRun self key1 key2 before after) :
    after.heap address = before.heap address := by
  cases run with
  | union lookup1 lookup2 find1 find2 link =>
    have first := sourceUfDsuFindInternal_arrayFrame typed find1
    have second := sourceUfDsuFindInternal_arrayFrame (first.trans typed) find2
    exact (sourceUfDsuOrderedLink_arrayFrame (second.trans (first.trans typed)) link).trans (second.trans first)

inductive SourceUfOperationsRun : OwnedHeap → OwnedHeap → Prop where
  | done (state : OwnedHeap) : SourceUfOperationsRun state state
  | find {before middle after : OwnedHeap} {self : Nat} {key value : Int}
      (head : SourceOfflineDsuFindRun self key before value middle)
      (tail : SourceUfOperationsRun middle after) : SourceUfOperationsRun before after
  | union {before middle after : OwnedHeap} {self : Nat} {key1 key2 : Int}
      (head : SourceOfflineDsuOrderedUnionRun self key1 key2 before middle)
      (tail : SourceUfOperationsRun middle after) : SourceUfOperationsRun before after

theorem sourceUfOperations_arrayFrame {before after : OwnedHeap} {address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceUfOperationsRun before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | find head tail ih =>
    have first := sourceUfDsuFind_arrayFrame typed head
    exact (ih (first.trans typed)).trans first
  | union head tail ih =>
    have first := sourceUfDsuOrderedUnion_arrayFrame typed head
    exact (ih (first.trans typed)).trans first

theorem sourceUfCapture_operations_restore_links {before captured changed after : OwnedHeap}
    {forest list : Nat} {links : List UfSavedLink}
    (capture : SourceUfLinksCaptureRun forest list before links captured)
    (operations : SourceUfOperationsRun captured changed)
    (restore : SourceUfRestoreValuesRun list changed after) : UfCapturedLinksReads after.heap links := by
  have data := sourceUfLinksCapture_contents capture
  have listFrame := sourceUfOperations_arrayFrame data.1 operations
  have contents : UfSavedLinksContents changed.heap links := by
    intro link member
    exact (sourceUfOperations_arrayFrame (data.2 link member) operations).trans (data.2 link member)
  exact sourceUfRestoreValues_originalLinks (sourceUfLinksCapture_reads capture) (listFrame.trans data.1) contents restore

-- Every original forest entry is restored, without an unchanged after-state.
theorem sourceUfCapture_operations_restore_forest {before captured changed after : OwnedHeap}
    {forest list : Nat} {links : List UfSavedLink}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap forest = some (.dictionary entries order))
    (complete : ∀ key, entries key ≠ none → key ∈ order)
    (capture : SourceUfLinksCaptureRun forest list before links captured)
    (operations : SourceUfOperationsRun captured changed)
    (restore : SourceUfRestoreValuesRun list changed after) :
    ∀ key item, entries key = some (.reference item) →
      sourceOfflineDsuParent after.heap item = sourceOfflineDsuParent before.heap item ∧
      sourceOfflineDsuRank after.heap item = sourceOfflineDsuRank before.heap item := by
  have saved := sourceUfLinksCapture_reads capture
  have restored := sourceUfCapture_operations_restore_links capture operations restore
  intro key item entry
  obtain ⟨link,member,keyEqual,itemEqual⟩ := sourceUfLinksCapture_coversForest typed complete entry capture
  have old := saved link member
  have current := restored link member
  exact ⟨by simpa only [itemEqual] using current.1.trans old.1.symm,
    by simpa only [itemEqual] using current.2.trans old.2.symm⟩

-- Source iteration records native keys exactly once when the BEFORE order does.
theorem sourceUfLinksCapture_keys_once {before after : OwnedHeap} {forest list : Nat}
    {links : List UfSavedLink} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap forest = some (.dictionary entries order))
    (unique : order.Nodup) (capture : SourceUfLinksCaptureRun forest list before links after) :
    (links.map (fun link => link.key)).Nodup := by
  rw [sourceUfLinksCapture_keys typed capture]
  exact unique

end LNF.Reducible.DfsD3
