module

public import LNF.Reducible.SourceUfSavedRowsRestore

public section

/-! Necessary old-row restore domain: actual copy allocation makes every saved
    copied row fresh relative to all original objects; no owner oracle. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem ufFresh_existingFrame {origin current : Heap} {address : Nat}
    (frame : ExistingObjectFrame origin current) (fresh : current address = none) : origin address = none := by
  cases typed : origin address with
  | none => rfl
  | some object =>
    have retained := (frame _ _ typed).trans typed
    rw [fresh] at retained
    cases retained

theorem ufDictionaryListCopyLoop_freshCells {origin : Heap} {before after : OwnedHeap}
    {source temporary : Nat} {family : Int → StorageRole} {keys : List Int}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap temporary = some (.dictionary entries order))
    (frame : ExistingObjectFrame origin before.heap)
    (temporaryFresh : origin temporary = none)
    (initial : ∀ key cell, entries key = some (.reference cell) → origin cell = none)
    (run : DictionaryListCopyLoop source temporary family keys before after) :
    ∀ key cell, readSubscript after.heap (.reference temporary) (.integer key) = some (.reference cell) → origin cell = none := by
  induction run generalizing entries order with
  | done =>
    intro key cell read
    exact initial key cell (by simpa only [readSubscript,typed] using read)
  | @step key keys before middle after value copied item copy tail ih =>
    cases copy with
    | @copy sourceAddress values allocated assigned reference read allocate assign =>
      have allocatedTyped := (allocateOwned_existingObjects allocate _ _ typed).trans typed
      have middleTyped := dictionaryWrite_dictionary _ _ _ _ _ _ _ allocatedTyped assign
      have copiedFresh := ufFresh_existingFrame frame (allocateOwned_fresh allocate)
      have middleFrame : ExistingObjectFrame origin assigned := by
        intro address object oldTyped
        have separate : address ≠ temporary := by
          intro same; rw [same,temporaryFresh] at oldTyped; cases oldTyped
        have old := (frame _ _ oldTyped).trans oldTyped
        exact (dictionaryWrite_addressFrame assign separate).trans (allocateOwned_existingObjects allocate _ _ old)
          |>.trans (frame _ _ oldTyped)
      have middleFresh : ∀ current cell,
          (if current = key then some (Value.reference copied) else entries current) = some (.reference cell) → origin cell = none := by
        intro current cell entry
        by_cases same : current = key
        · have equal : copied = cell := Value.reference.inj (Option.some.inj (by simpa [same] using entry))
          simpa only [equal] using copiedFresh
        · exact initial current cell (by simpa [same] using entry)
      exact ih middleTyped middleFrame middleFresh

theorem sourceUfListCapture_freshCells {before after : OwnedHeap} {source temporary : Nat} {family : Int → StorageRole}
    (run : SourceListComprehensionRun source temporary family before after) :
    ∀ key cell, readSubscript after.heap (.reference temporary) (.integer key) = some (.reference cell) → before.heap cell = none := by
  cases run with
  | build items allocate loop =>
    exact ufDictionaryListCopyLoop_freshCells (allocateOwned_new_role allocate).2
      (allocateOwned_existingObjects allocate) (allocateOwned_fresh allocate)
      (by intro key cell entry; cases entry) loop

theorem sourceUfDfsCapture_freshRows {before after : OwnedHeap} {tree children intervals reverse tuple : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) :
    (∀ key cell, readSubscript after.heap (.reference snapshot.children) (.integer key) = some (.reference cell) → before.heap cell = none) ∧
    (∀ key cell, readSubscript after.heap (.reference snapshot.intervals) (.integer key) = some (.reference cell) → before.heap cell = none) := by
  cases run with
  | snapshot childField child parentField parent rootField roots level clock rev returnTuple =>
    have h1 := sourceListComprehension_existingFrame child
    have h2 := sourceSnapshotShallowDictionary_existingFrame parent
    have h3 := sourceSnapshotList_existingFrame roots
    have h4 := sourceSnapshotLevel_existingFrame level
    have h5 := sourceListComprehension_existingFrame clock
    have h6 := sourceSnapshotShallowDictionary_existingFrame rev
    have h7 := allocateOwned_existingObjects returnTuple
    have earlierFrame := existingObjects_trans h1 (existingObjects_trans h2 (existingObjects_trans h3 h4))
    have childData := sourceListComprehension_data reads.childrenData reads.childKeysUnique reads.childKeysComplete child
    have intervalData := sourceListComprehension_data (snapshotDictionaryLists_existingFrame reads.intervalData earlierFrame)
      reads.intervalKeysUnique reads.intervalKeysComplete clock
    have intervalSuffix := existingObjects_trans h6 h7
    have childSuffix := existingObjects_trans h2 (existingObjects_trans h3
      (existingObjects_trans h4 (existingObjects_trans h5 intervalSuffix)))
    constructor
    · intro key cell read
      have actual := (existingObjects_subscript childSuffix childData.typed (.integer key)).symm.trans read
      exact sourceUfListCapture_freshCells child key cell actual
    · intro key cell read
      have actual := (existingObjects_subscript intervalSuffix intervalData.typed (.integer key)).symm.trans read
      exact ufFresh_existingFrame earlierFrame (sourceUfListCapture_freshCells clock key cell actual)

end LNF.Reducible.DfsD3
