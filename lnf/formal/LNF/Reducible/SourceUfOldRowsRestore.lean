module

public import LNF.Reducible.SourceUfCapturedRowsDomain

public section

/-! Prepared helper's two old-row blocks: items()/subscript/slice, then
    clear/update from saved old references. This is a literal block theorem;
    the enclosing tuple/rebind/probe and interleaved restore frames remain
    caller obligations. No restored output is an input. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem ufDictionaryMutation_arrayFrame {before after : Heap} {address : Nat}
    {values : List Value} (typed : before address = some (.array values))
    (run : DictionaryMutation before after) : after address = before address := by
  cases run with
  | change dictionary =>
    apply replaceObject_other
    intro same
    rw [same,dictionary] at typed
    cases typed

theorem sourceUfShallowRestore_arrayFrame {before after : OwnedHeap}
    {target source address : Nat} {values : List Value}
    (typed : before.heap address = some (.array values))
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore clear update =>
    have first := ufDictionaryMutation_arrayFrame typed (dictionaryClear_mutation clear)
    exact (ufDictionaryMutation_arrayFrame (first.trans typed)
      (dictionaryUpdate_dictionaryMutation update)).trans first

theorem sourceUfShallowRestore_contents {before after : OwnedHeap} {target source : Nat}
    {old entries : Int → Option Value} {oldOrder order : List Int}
    (targetRead : before.heap target = some (.dictionary old oldOrder))
    (sourceRead : before.heap source = some (.dictionary entries order))
    (different : source ≠ target)
    (run : SourceShallowDictionaryRestoreRun target source before after) :
    after.heap target = some (.dictionary entries order) := by
  cases run with
  | restore clear update =>
    have cleared := dictionaryClear_result targetRead clear
    have targetEmpty : _ := replaceObject_at before.heap target (.dictionary (fun _ => none) [])
    have sourceFrame := replaceObject_other before.heap target source
      (.dictionary (fun _ => none) []) different
    rw [← cleared] at targetEmpty sourceFrame
    exact dictionaryUpdate_empty targetEmpty (sourceFrame.trans sourceRead) update

inductive SourceUfOldRowsRestoreRun (target oldRows savedRows : Nat)
    (rows : List UfSavedRow) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {middle after : OwnedHeap}
      (rowsRun : SourceUfSavedRowsRestoreRun oldRows savedRows rows before middle)
      (dictionaryRun : SourceShallowDictionaryRestoreRun target oldRows middle after) :
      SourceUfOldRowsRestoreRun target oldRows savedRows rows before after

theorem sourceUfInsertionRestore_oldRows {origin : Heap} {before after : OwnedHeap}
    {target oldRows savedRows : Nat} {rows : List UfSavedRow}
    {entries live : Int → Option Value} {order liveOrder : List Int}
    (savedRefs : before.heap oldRows = some (.dictionary entries order))
    (targetTyped : before.heap target = some (.dictionary live liveOrder))
    (different : oldRows ≠ target)
    (complete : ∀ key, entries key ≠ none → key ∈ order)
    (original : UfOriginalRowsReads origin rows)
    (separate : UfSavedRowsSeparate rows)
    (contents : UfSavedRowsContents before.heap rows)
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    after.heap target = some (.dictionary entries order) ∧
    (∀ row, row ∈ rows → after.heap row.row = origin row.row) ∧
    (∀ key address, entries key = some (.reference address) → after.heap address = origin address) := by
  cases run with
  | restore rowsRun dictionaryRun =>
    have all := sourceUfSavedRowsRestore_allEntries savedRefs complete original separate contents rowsRun
    cases rowsRun with
    | restore iteration keys loop =>
      have savedFrame := sourceUfSavedRowsRestoreLoop_dictionaryFrame savedRefs loop
      have targetFrame := sourceUfSavedRowsRestoreLoop_dictionaryFrame targetTyped loop
      have values := sourceUfSavedRowsRestore_values (ufOriginalRows_consistent original) separate contents loop
      have originals := sourceUfSavedRowsRestore_originalValues original separate contents loop
      refine ⟨sourceUfShallowRestore_contents (targetFrame.trans targetTyped)
        (savedFrame.trans savedRefs) different dictionaryRun, ?_, ?_⟩
      · intro row member
        exact (sourceUfShallowRestore_arrayFrame (values row member) dictionaryRun).trans (originals row member)
      · intro key address entry
        have old := all key address entry
        have inOrder : key ∈ order := complete key (by rw [entry]; intro h; cases h)
        have same := Object.dictionary.inj (Option.some.inj (iteration.symm.trans savedRefs))
        have keyOrder := keys.trans same.2
        rw [← keyOrder] at inOrder
        obtain ⟨row,member,equal⟩ := List.mem_map.mp inOrder
        have ref := sourceUfSavedRowsRestoreLoop_refs savedRefs loop row member
        have rowEqual : row.row = address := by
          have equality : some (Value.reference row.row) = some (.reference address) :=
            ref.symm.trans (by simpa [equal] using entry)
          exact Value.reference.inj (Option.some.inj equality)
        have typed := values row member
        rw [rowEqual] at typed
        exact (sourceUfShallowRestore_arrayFrame typed dictionaryRun).trans old

-- The input protection is equality of actual saved objects at block entry,
-- not equality of a desirable restored state. Deriving it through the caller
-- is deliberately separate from this source block theorem.
theorem sourceUfInsertionRestore_capturedChildRows {before captured probe after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload} {rows : List UfSavedRow}
    {live : Int → Option Value} {liveOrder : List Int}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (protectedRefs : probe.heap saved.childRows = captured.heap saved.childRows)
    (protectedArrays : ∀ row, row ∈ rows → probe.heap row.source = captured.heap row.source)
    (targetTyped : probe.heap targets.children = some (.dictionary live liveOrder))
    (different : saved.childRows ≠ targets.children)
    (complete : ∀ key, data.childRefs key ≠ none → key ∈ data.childOrder)
    (restore : SourceUfOldRowsRestoreRun targets.children saved.childRows saved.dfs.children rows probe after) :
    after.heap targets.children = before.heap targets.children ∧
    (∀ key address, data.childRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have domain := (sourceUfCapture_savedRowsDomain reads capture).1 rows selection
  have capturedValues := sourceUfInsertionCapture_savedValues reads capture
  have inputContents : UfSavedRowsContents probe.heap rows := by
    intro row member
    exact (protectedArrays row member).trans (domain.2.1 row member)
  have result := sourceUfInsertionRestore_oldRows (protectedRefs.trans capturedValues.children)
    targetTyped different complete domain.1 domain.2.2 inputContents restore
  exact ⟨result.1.trans reads.children.symm,result.2.2⟩

theorem sourceUfInsertionRestore_capturedIntervalRows {before captured probe after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload} {rows : List UfSavedRow}
    {live : Int → Option Value} {liveOrder : List Int}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.intervalRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.intervals) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.intervals row.key = some row.values)
    (protectedRefs : probe.heap saved.intervalRows = captured.heap saved.intervalRows)
    (protectedArrays : ∀ row, row ∈ rows → probe.heap row.source = captured.heap row.source)
    (targetTyped : probe.heap targets.intervals = some (.dictionary live liveOrder))
    (different : saved.intervalRows ≠ targets.intervals)
    (complete : ∀ key, data.intervalRefs key ≠ none → key ∈ data.intervalOrder)
    (restore : SourceUfOldRowsRestoreRun targets.intervals saved.intervalRows saved.dfs.intervals rows probe after) :
    after.heap targets.intervals = before.heap targets.intervals ∧
    (∀ key address, data.intervalRefs key = some (.reference address) → after.heap address = before.heap address) := by
  have domain := (sourceUfCapture_savedRowsDomain reads capture).2 rows selection
  have capturedValues := sourceUfInsertionCapture_savedValues reads capture
  have inputContents : UfSavedRowsContents probe.heap rows := by
    intro row member
    exact (protectedArrays row member).trans (domain.2.1 row member)
  have result := sourceUfInsertionRestore_oldRows (protectedRefs.trans capturedValues.intervals)
    targetTyped different complete domain.1 domain.2.2 inputContents restore
  exact ⟨result.1.trans reads.intervals.symm,result.2.2⟩

end LNF.Reducible.DfsD3
