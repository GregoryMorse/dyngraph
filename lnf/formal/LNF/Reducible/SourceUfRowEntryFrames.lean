module

public import LNF.Reducible.SourceUfOldRowsRestore

public section

/-! Saved old-row dictionaries are fresh at actual capture. Actual old-forest
    find/ordered-union writes preserve dictionaries and copied row arrays.
    This discharges the UF-operation subphase, not all registration/DFS/rebuild
    phases of the caller or the interleaved restore prefix. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionCapture_rowDictionariesFresh {before after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    before.heap saved.childRows = none ∧ before.heap saved.intervalRows = none := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have first := sourceDfsSnapshot_existingFrame dfs
    have second := existingObjects_trans first (sourceSnapshotShallowDictionary_existingFrame childCopy)
    constructor
    · cases childCopy with
      | copy read allocate => exact ufFresh_existingFrame first (allocateOwned_fresh allocate)
    · cases intCopy with
      | copy read allocate => exact ufFresh_existingFrame second (allocateOwned_fresh allocate)

theorem sourceUfInsertionCapture_rowDictionariesSeparate {before after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    saved.childRows ≠ targets.children ∧ saved.intervalRows ≠ targets.intervals := by
  have fresh := sourceUfInsertionCapture_rowDictionariesFresh run
  constructor
  · intro same
    have present := reads.children
    rw [← same,fresh.1] at present
    cases present
  · intro same
    have present := reads.intervals
    rw [← same,fresh.2] at present
    cases present

theorem ufAttributeAssign_dictionaryFrame {before after : OwnedHeap} {item address : Nat}
    {name : String} {value : Value} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : ownedTreeAttributeAssign before item name value = some after) :
    after.heap address = before.heap address := by
  have actual := ownedTreeAttributeAssign_heapRun run
  cases targetTyped : before.heap item <;> simp [treeAttributeAssign,targetTyped] at actual
  rename_i object
  cases object <;> simp at actual
  have separate : address ≠ item := by
    intro same; rw [same,targetTyped] at typed; cases typed
  exact treeAttributeAssign_other targetTyped (ownedTreeAttributeAssign_heapRun run) separate

theorem sourceUfDsuCompression_dictionaryFrame {before after : OwnedHeap} {root item address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceOfflineDsuCompressionRun root item before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | next read guard assignmentRead write tail ih =>
    have first := ufAttributeAssign_dictionaryFrame typed write
    exact (ih (first.trans typed)).trans first

theorem sourceUfDsuFindInternal_dictionaryFrame {before after : OwnedHeap} {item root address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceOfflineDsuFindInternalRun item before root after) : after.heap address = before.heap address := by
  cases run with
  | find walk compression => exact sourceUfDsuCompression_dictionaryFrame typed compression

theorem sourceUfDsuFind_dictionaryFrame {before after : OwnedHeap} {self address : Nat}
    {key value : Int} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceOfflineDsuFindRun self key before value after) : after.heap address = before.heap address := by
  cases run with
  | find lookup internal valueRead => exact sourceUfDsuFindInternal_dictionaryFrame typed internal

theorem sourceUfDsuOrderedLink_dictionaryFrame {before after : OwnedHeap} {root1 root2 address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceOfflineDsuOrderedLinkRun root1 root2 before after) : after.heap address = before.heap address := by
  cases run with
  | same guard => rfl
  | different guard parent rank1Read rank2Read ranks => exact ufAttributeAssign_dictionaryFrame typed parent
  | equal guard parent rank1Read rank2Read ranks increment =>
    have first := ufAttributeAssign_dictionaryFrame typed parent
    exact (ufAttributeAssign_dictionaryFrame (first.trans typed) increment).trans first

theorem sourceUfDsuOrderedUnion_dictionaryFrame {before after : OwnedHeap} {self address : Nat}
    {key1 key2 : Int} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceOfflineDsuOrderedUnionRun self key1 key2 before after) : after.heap address = before.heap address := by
  cases run with
  | union lookup1 lookup2 find1 find2 link =>
    have first := sourceUfDsuFindInternal_dictionaryFrame typed find1
    have second := sourceUfDsuFindInternal_dictionaryFrame (first.trans typed) find2
    exact (sourceUfDsuOrderedLink_dictionaryFrame (second.trans (first.trans typed)) link).trans (second.trans first)

theorem sourceUfOperations_dictionaryFrame {before after : OwnedHeap} {address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfOperationsRun before after) : after.heap address = before.heap address := by
  induction run with
  | done => rfl
  | find head tail ih =>
    have first := sourceUfDsuFind_dictionaryFrame typed head
    exact (ih (first.trans typed)).trans first
  | union head tail ih =>
    have first := sourceUfDsuOrderedUnion_dictionaryFrame typed head
    exact (ih (first.trans typed)).trans first

theorem sourceUfInsertionRestore_rowEntryFrames {before captured probe : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe) :
    probe.heap saved.childRows = captured.heap saved.childRows ∧
    probe.heap saved.intervalRows = captured.heap saved.intervalRows ∧
    probe.heap targets.children = before.heap targets.children ∧
    probe.heap targets.intervals = before.heap targets.intervals ∧
    (∀ rows : List UfSavedRow,
      (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.children row.key = some row.values) →
      ∀ row, row ∈ rows → probe.heap row.source = captured.heap row.source) ∧
    (∀ rows : List UfSavedRow,
      (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.intervals row.key = some row.values) →
      ∀ row, row ∈ rows → probe.heap row.source = captured.heap row.source) := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have frame := sourceUfInsertionCapture_existingFrame capture
  have children := (frame _ _ reads.children).trans reads.children
  have intervals := (frame _ _ reads.intervals).trans reads.intervals
  have domains := sourceUfCapture_savedRowsDomain reads capture
  refine ⟨sourceUfOperations_dictionaryFrame contents.children operations,
    sourceUfOperations_dictionaryFrame contents.intervals operations,
    (sourceUfOperations_dictionaryFrame children operations).trans (frame _ _ reads.children),
    (sourceUfOperations_dictionaryFrame intervals operations).trans (frame _ _ reads.intervals),?_,?_⟩
  · intro rows selection row member
    exact sourceUfOperations_arrayFrame ((domains.1 rows selection).2.1 row member) operations
  · intro rows selection row member
    exact sourceUfOperations_arrayFrame ((domains.2 rows selection).2.1 row member) operations

end LNF.Reducible.DfsD3
