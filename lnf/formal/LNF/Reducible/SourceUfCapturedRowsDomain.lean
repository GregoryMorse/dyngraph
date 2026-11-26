module

public import LNF.Reducible.SourceUfCapturedRowFreshness

public section

/-! Derive saved-row restore premises through complete insertion capture.
    Row records select actual native dictionary/subscript reads; their values
    are indexed by ordinary BEFORE payload data, not desired AFTER contents. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionCapture_freshRows {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    (∀ key cell, readSubscript after.heap (.reference saved.dfs.children) (.integer key) = some (.reference cell) → before.heap cell = none) ∧
    (∀ key cell, readSubscript after.heap (.reference saved.dfs.intervals) (.integer key) = some (.reference cell) → before.heap cell = none) := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have suffix := existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame intCopy)
        (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame forestCopy)
          (existingObjects_trans (sourceUfLinksCapture_existingFrame linkCopy)
            (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame parentsCopy)
              (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame typesCopy)
                (existingObjects_trans (sourceSnapshotList_existingFrame countsCopy) (allocateOwned_existingObjects returnTuple)))))))
    have contents := sourceDfsSnapshot_contents reads.dfs dfs
    have fresh := sourceUfDfsCapture_freshRows reads.dfs dfs
    constructor
    · intro key cell read
      exact fresh.1 key cell ((existingObjects_subscript suffix contents.children.typed (.integer key)).symm.trans read)
    · intro key cell read
      exact fresh.2 key cell ((existingObjects_subscript suffix contents.intervals.typed (.integer key)).symm.trans read)

theorem ufSavedRowsDomain_ofCopies {origin captured : Heap} {original saved : Nat}
    {data : Int → Option (List Value)} {originalOrder savedOrder : List Int} {rows : List UfSavedRow}
    (old : SnapshotDictionaryLists origin original data originalOrder)
    (copy : SnapshotDictionaryLists captured saved data savedOrder)
    (fresh : ∀ key cell, readSubscript captured (.reference saved) (.integer key) = some (.reference cell) → origin cell = none)
    (selection : ∀ row, row ∈ rows →
      readSubscript origin (.reference original) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured (.reference saved) (.integer row.key) = some (.reference row.source) ∧
      data row.key = some row.values) :
    UfOriginalRowsReads origin rows ∧ UfSavedRowsContents captured rows ∧ UfSavedRowsSeparate rows := by
  have originals : UfOriginalRowsReads origin rows := by
    intro row member
    have selected := selection row member
    have entry : snapshotStoredEntries origin original row.key = some (.reference row.row) := by
      simpa only [readSubscript,old.typed] using selected.1
    obtain ⟨cell,values,reference,typed,actual⟩ := old.cells _ _ entry
    have cellEqual := Value.reference.inj reference
    have valuesEqual := Option.some.inj (actual.symm.trans selected.2.2)
    simpa only [← cellEqual,valuesEqual] using typed
  have copies : UfSavedRowsContents captured rows := by
    intro row member
    have selected := selection row member
    have entry : snapshotStoredEntries captured saved row.key = some (.reference row.source) := by
      simpa only [readSubscript,copy.typed] using selected.2.1
    obtain ⟨cell,values,reference,typed,actual⟩ := copy.cells _ _ entry
    have cellEqual := Value.reference.inj reference
    have valuesEqual := Option.some.inj (actual.symm.trans selected.2.2)
    simpa only [← cellEqual,valuesEqual] using typed
  refine ⟨originals,copies,?_⟩
  intro a ma b mb same
  have present := originals a ma
  have absent := fresh b.key b.source (selection b mb).2.1
  rw [same,absent] at present
  cases present

-- Both old child and old interval row domains are derived, including aliases.
theorem sourceUfCapture_savedRowsDomain {before captured : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (run : SourceUfInsertionCaptureRun self targets saved before links captured) :
    (∀ rows : List UfSavedRow,
      (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.children row.key = some row.values) →
      UfOriginalRowsReads before.heap rows ∧ UfSavedRowsContents captured.heap rows ∧ UfSavedRowsSeparate rows) ∧
    (∀ rows : List UfSavedRow,
      (∀ row, row ∈ rows →
        readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
        readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
        data.dfs.intervals row.key = some row.values) →
      UfOriginalRowsReads before.heap rows ∧ UfSavedRowsContents captured.heap rows ∧ UfSavedRowsSeparate rows) := by
  have contents := sourceUfInsertionCapture_savedValues reads run
  have fresh := sourceUfInsertionCapture_freshRows reads run
  constructor
  · intro rows selection
    apply ufSavedRowsDomain_ofCopies reads.dfs.childrenData contents.dfs.children fresh.1
    intro row member
    have selected := selection row member
    refine ⟨?_,selected.2⟩
    simpa only [readSubscript,contents.children,reads.children] using selected.1
  · intro rows selection
    apply ufSavedRowsDomain_ofCopies reads.dfs.intervalData contents.dfs.intervals fresh.2
    intro row member
    have selected := selection row member
    refine ⟨?_,selected.2⟩
    simpa only [readSubscript,contents.intervals,reads.intervals] using selected.1

end LNF.Reducible.DfsD3
