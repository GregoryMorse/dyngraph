module

public import LNF.Reducible.SourceUfRowsOperationsRestore

public section

/-! Literal tuple unpack and three DFS-reference assignments in the prepared
    helper. Unpack reads the current array and checks arity; local values are
    selected from that read, rather than asserted equal to the captured tuple.
    Pred/root/level interleaves and other probe phases remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfTupleUnpackRun (arity tuple : Nat) (state : OwnedHeap)
    (values : List Value) : Prop where
  | unpack (read : state.heap tuple = some (.array values))
      (length : values.length = arity) : SourceUfTupleUnpackRun arity tuple state values

inductive SourceUfInsertionRestorePrefixRun (self tuple : Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | restore {outer inner : List Value} {tree intervals reverse : Value} {snapshot : Nat}
      {treeBound intervalBound after : OwnedHeap}
      (outerUnpack : SourceUfTupleUnpackRun 17 tuple before outer)
      (treeLocal : outer[0]? = some tree)
      (intervalLocal : outer[1]? = some intervals)
      (reverseLocal : outer[2]? = some reverse)
      (snapshotLocal : outer[3]? = some (.reference snapshot))
      (innerUnpack : SourceUfTupleUnpackRun 6 snapshot before inner)
      (treeWrite : ownedTreeAttributeAssign before self "dfs_tree" tree = some treeBound)
      (intervalWrite : ownedTreeAttributeAssign treeBound self "dfs_int" intervals = some intervalBound)
      (reverseWrite : ownedTreeAttributeAssign intervalBound self "dfs_revint" reverse = some after) :
      SourceUfInsertionRestorePrefixRun self tuple before after

theorem sourceUfRestorePrefix_arrayFrame {before after : OwnedHeap} {self tuple address : Nat}
    {values : List Value} (typed : before.heap address = some (.array values))
    (run : SourceUfInsertionRestorePrefixRun self tuple before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
    have first := ufAttributeAssign_arrayFrame typed treeWrite
    have second := ufAttributeAssign_arrayFrame (first.trans typed) intervalWrite
    exact (ufAttributeAssign_arrayFrame (second.trans (first.trans typed)) reverseWrite).trans (second.trans first)

theorem sourceUfRestorePrefix_dictionaryFrame {before after : OwnedHeap} {self tuple address : Nat}
    {entries : Int → Option Value} {order : List Int}
    (typed : before.heap address = some (.dictionary entries order))
    (run : SourceUfInsertionRestorePrefixRun self tuple before after) :
    after.heap address = before.heap address := by
  cases run with
  | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
    have first := ufAttributeAssign_dictionaryFrame typed treeWrite
    have second := ufAttributeAssign_dictionaryFrame (first.trans typed) intervalWrite
    exact (ufAttributeAssign_dictionaryFrame (second.trans (first.trans typed)) reverseWrite).trans (second.trans first)

theorem sourceUfCapture_operations_unpack {before captured probe : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload} {outer inner : List Value}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (outerRun : SourceUfTupleUnpackRun 17 saved.tuple probe outer)
    (innerRun : SourceUfTupleUnpackRun 6 saved.dfsTuple probe inner) :
    outer = ufInsertionTupleValues targets saved ∧ inner = snapshotTupleValues saved.dfs := by
  have outerTyped := sourceUfInsertionCapture_tuple capture
  have innerTyped := (sourceUfInsertionCapture_savedValues reads capture).dfsTuple
  have outerCurrent := (sourceUfOperations_arrayFrame outerTyped operations).trans outerTyped
  have innerCurrent := (sourceUfOperations_arrayFrame innerTyped operations).trans innerTyped
  cases outerRun with
  | unpack read length =>
    cases innerRun with
    | unpack innerRead innerLength =>
      exact ⟨Object.array.inj (Option.some.inj (read.symm.trans outerCurrent)),
        Object.array.inj (Option.some.inj (innerRead.symm.trans innerCurrent))⟩

theorem sourceUfInsertionRestore_prefixOldReferences {before captured probe after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference targets.reverse) := by
  have tupleTyped := sourceUfInsertionCapture_tuple capture
  have current := (sourceUfOperations_arrayFrame tupleTyped operations).trans tupleTyped
  cases prefixRun with
  | restore outerUnpack treeLocal intervalLocal reverseLocal snapshotLocal innerUnpack treeWrite intervalWrite reverseWrite =>
    cases outerUnpack with
    | unpack read length =>
      have equal := Object.array.inj (Option.some.inj (read.symm.trans current))
      have treeEqual : _ := treeLocal
      have intervalEqual : _ := intervalLocal
      have reverseEqual : _ := reverseLocal
      simp only [equal,ufInsertionTupleValues,List.getElem?_cons_zero,List.getElem?_cons_succ] at treeEqual intervalEqual reverseEqual
      have treeResult := ufAttributeAssign_read treeWrite "dfs_tree"
      have treeSecond := ufAttributeAssign_read intervalWrite "dfs_tree"
      have treeFinal := ufAttributeAssign_read reverseWrite "dfs_tree"
      have intervalResult := ufAttributeAssign_read intervalWrite "dfs_int"
      have intervalFinal := ufAttributeAssign_read reverseWrite "dfs_int"
      have reverseResult := ufAttributeAssign_read reverseWrite "dfs_revint"
      simp at treeResult treeSecond treeFinal intervalResult intervalFinal reverseResult
      constructor
      · exact treeFinal.trans (treeSecond.trans (treeResult.trans treeEqual.symm))
      constructor
      · exact intervalFinal.trans (intervalResult.trans intervalEqual.symm)
      · exact reverseResult.trans reverseEqual.symm

theorem sourceUfInsertionRestore_prefixRowsFrame {before captured probe after : OwnedHeap}
    {self : Nat} {targets : UfInsertionTargets} {saved : UfInsertionSaved}
    {links : List UfSavedLink} {data : UfInsertionPayload} {rows : List UfSavedRow}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (operations : SourceUfOperationsRun captured probe)
    (selection : ∀ row, row ∈ rows →
      readSubscript captured.heap (.reference saved.childRows) (.integer row.key) = some (.reference row.row) ∧
      readSubscript captured.heap (.reference saved.dfs.children) (.integer row.key) = some (.reference row.source) ∧
      data.dfs.children row.key = some row.values)
    (prefixRun : SourceUfInsertionRestorePrefixRun self saved.tuple probe after) :
    after.heap saved.childRows = captured.heap saved.childRows ∧
    (∀ row, row ∈ rows → after.heap row.source = captured.heap row.source) ∧
    after.heap targets.children = before.heap targets.children := by
  have contents := sourceUfInsertionCapture_savedValues reads capture
  have frames := sourceUfInsertionRestore_rowEntryFrames reads capture operations
  have sourceContents := (sourceUfCapture_savedRowsDomain reads capture).1 rows selection
  have targetTyped := frames.2.2.1.trans reads.children
  refine ⟨(sourceUfRestorePrefix_dictionaryFrame (frames.1.trans contents.children) prefixRun).trans frames.1,?_,
    (sourceUfRestorePrefix_dictionaryFrame targetTyped prefixRun).trans frames.2.2.1⟩
  intro row member
  have savedFrame := frames.2.2.2.2.1 rows selection row member
  exact (sourceUfRestorePrefix_arrayFrame (savedFrame.trans (sourceContents.2.1 row member)) prefixRun).trans savedFrame

end LNF.Reducible.DfsD3
