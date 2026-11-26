import resource
resource.setrlimit(resource.RLIMIT_AS,(256*1024**2,)*2)
from pathlib import Path
s='''import LNF.Reducible.SourceUfInsertionRestoreRun

/-! Row values are proof annotations, unused by the native items/subscript/slice
run. Relabeling preserves exactly the same states, keys and row/source receivers;
actual reads derive the captured selection domain for the relabeled list. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def ufNormalizeSavedRow (payload : Int → Option (List Value)) (row : UfSavedRow) : UfSavedRow :=
  {row with values := (payload row.key).getD []}

def ufNormalizeSavedRows (payload : Int → Option (List Value)) (rows : List UfSavedRow) : List UfSavedRow :=
  rows.map (ufNormalizeSavedRow payload)

private theorem loop_sourceRefs {before after : OwnedHeap} {oldRows savedRows : Nat}
    {rows : List UfSavedRow} {entries : Int → Option Value} {order : List Int}
    (typed : before.heap savedRows = some (.dictionary entries order))
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    ∀ row, row ∈ rows → entries row.key = some (.reference row.source) := by
  induction run with
  | done => intro row member; cases member
  | next head tail ih =>
    cases head with
    | restore targetRead sourceRead slice =>
      have first := arrayMutation_dictionary _ _ (arraySliceAssign_mutation slice) _ _ _ typed
      have rest := ih (first.trans typed)
      intro row member
      rcases List.mem_cons.mp member with same | member
      · subst row; simpa only [readSubscript,typed] using sourceRead
      · exact rest row member

private theorem loop_normalize {before after : OwnedHeap} {oldRows savedRows : Nat}
    {rows : List UfSavedRow} (payload : Int → Option (List Value))
    (run : SourceUfSavedRowsRestoreLoop oldRows savedRows rows before after) :
    SourceUfSavedRowsRestoreLoop oldRows savedRows (ufNormalizeSavedRows payload rows) before after := by
  induction run with
  | done state => exact .done state
  | @next row rows before middle after head tail ih =>
    have normalizedHead : SourceUfSavedRowRestoreRun oldRows savedRows
        (ufNormalizeSavedRow payload row) before middle := by
      cases head with
      | restore targetRead sourceRead slice =>
        simp only [ufNormalizeSavedRow]
        exact .restore targetRead sourceRead slice
    exact .next normalizedHead ih

theorem sourceUfSavedRowsRestoreRun_normalized {origin : Heap} {before after : OwnedHeap}
    {oldRows savedRows : Nat} {rows : List UfSavedRow} {entries : Int → Option Value}
    {order payloadOrder : List Int} {payload : Int → Option (List Value)}
    (old : origin oldRows = some (.dictionary entries order))
    (copy : SnapshotDictionaryLists origin savedRows payload payloadOrder)
    (oldFrame : before.heap oldRows = origin oldRows)
    (copyFrame : before.heap savedRows = origin savedRows)
    (run : SourceUfSavedRowsRestoreRun oldRows savedRows rows before after) :
    SourceUfSavedRowsRestoreRun oldRows savedRows (ufNormalizeSavedRows payload rows) before after ∧
    (∀ row, row ∈ ufNormalizeSavedRows payload rows →
      readSubscript origin (.reference oldRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript origin (.reference savedRows) (.integer row.key) = some (.reference row.source) ∧
      payload row.key = some row.values) := by
  cases run with
  | restore iteration keys loop =>
    have targets := sourceUfSavedRowsRestoreLoop_refs (oldFrame.trans old) loop
    have sources := loop_sourceRefs (copyFrame.trans copy.typed) loop
    refine ⟨.restore iteration ?_ (loop_normalize payload loop),?_⟩
    · simpa only [ufNormalizeSavedRows,List.map_map,Function.comp_def,ufNormalizeSavedRow] using keys
    · intro row member
      obtain ⟨original,originalMember,equal⟩ := List.mem_map.mp member
      subst row
      have sourceEntry := sources original originalMember
      obtain ⟨cell,values,reference,typed,actual⟩ := copy.cells _ _ sourceEntry
      refine ⟨?_,?_,?_⟩
      · simpa only [ufNormalizeSavedRow,readSubscript,old] using targets original originalMember
      · simpa only [ufNormalizeSavedRow,readSubscript,copy.typed] using sourceEntry
      · simp only [ufNormalizeSavedRow,actual,Option.getD_some]

theorem sourceUfOldRowsRestoreRun_normalized {origin : Heap} {before after : OwnedHeap}
    {target oldRows savedRows : Nat} {rows : List UfSavedRow} {entries : Int → Option Value}
    {order payloadOrder : List Int} {payload : Int → Option (List Value)}
    (old : origin oldRows = some (.dictionary entries order))
    (copy : SnapshotDictionaryLists origin savedRows payload payloadOrder)
    (oldFrame : before.heap oldRows = origin oldRows)
    (copyFrame : before.heap savedRows = origin savedRows)
    (run : SourceUfOldRowsRestoreRun target oldRows savedRows rows before after) :
    SourceUfOldRowsRestoreRun target oldRows savedRows (ufNormalizeSavedRows payload rows) before after ∧
    (∀ row, row ∈ ufNormalizeSavedRows payload rows →
      readSubscript origin (.reference oldRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript origin (.reference savedRows) (.integer row.key) = some (.reference row.source) ∧
      payload row.key = some row.values) := by
  cases run with
  | restore rowsRun dictionaryRun =>
    have normalized := sourceUfSavedRowsRestoreRun_normalized old copy oldFrame copyFrame rowsRun
    exact ⟨.restore normalized.1 dictionaryRun,normalized.2⟩

end LNF.Reducible.DfsD3
'''
Path('lnf/formal/LNF/Reducible/SourceUfNormalizedRows.lean').write_text(s)
