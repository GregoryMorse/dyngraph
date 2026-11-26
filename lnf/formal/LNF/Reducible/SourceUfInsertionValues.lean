module

public import LNF.Reducible.SourceUfInsertionLinks

public section

/-! All non-link payloads of the prepared17 capture from ordinary BEFORE data.
    Native dictionary orders, keys and row references are retained exactly.
    These are logical capture results, not whole caller/physical rollback. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfInsertionPayload where
  dfs : DfsSnapshotPayload
  childRefs : Int → Option Value
  childOrder : List Int
  intervalRefs : Int → Option Value
  intervalOrder : List Int
  forest : Int → Option Value
  forestOrder : List Int
  parents : Int → Option Value
  parentOrder : List Int
  types : Int → Option Value
  typeOrder : List Int
  counts : List Value

structure UfInsertionPayloadReads (heap : Heap) (targets : UfInsertionTargets) (data : UfInsertionPayload) : Prop where
  dfs : DfsSnapshotReads heap targets.tree targets.children targets.intervals targets.reverse data.dfs
  children : heap targets.children = some (.dictionary data.childRefs data.childOrder)
  intervals : heap targets.intervals = some (.dictionary data.intervalRefs data.intervalOrder)
  forest : heap targets.forest = some (.dictionary data.forest data.forestOrder)
  parents : heap targets.parents = some (.dictionary data.parents data.parentOrder)
  types : heap targets.types = some (.dictionary data.types data.typeOrder)
  counts : heap targets.counts = some (.array data.counts)

structure UfInsertionPayloadContents (heap : Heap) (saved : UfInsertionSaved) (data : UfInsertionPayload) : Prop where
  dfs : DfsSnapshotContents heap saved.dfs data.dfs
  dfsTuple : heap saved.dfsTuple = some (.array (snapshotTupleValues saved.dfs))
  children : heap saved.childRows = some (.dictionary data.childRefs data.childOrder)
  intervals : heap saved.intervalRows = some (.dictionary data.intervalRefs data.intervalOrder)
  forest : heap saved.forestValues = some (.dictionary data.forest data.forestOrder)
  parents : heap saved.parentValues = some (.dictionary data.parents data.parentOrder)
  types : heap saved.typeValues = some (.dictionary data.types data.typeOrder)
  counts : heap saved.countValues = some (.array data.counts)

theorem ufDfsSnapshotContents_frame {before after : Heap} {saved : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (contents : DfsSnapshotContents before saved data) (frame : ExistingObjectFrame before after) :
    DfsSnapshotContents after saved data :=
  ⟨snapshotDictionaryLists_existingFrame contents.children frame,
    (frame _ _ contents.parents).trans contents.parents,
    (frame _ _ contents.roots).trans contents.roots,
    snapshotLevelContents_frame contents.level frame,
    snapshotDictionaryLists_existingFrame contents.intervals frame,
    (frame _ _ contents.reverse).trans contents.reverse⟩

theorem sourceUfInsertionCapture_savedValues {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {data : UfInsertionPayload}
    (reads : UfInsertionPayloadReads before.heap targets data)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    UfInsertionPayloadContents after.heap saved data := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have h1 := sourceDfsSnapshot_existingFrame dfs
    have h2 := sourceSnapshotShallowDictionary_existingFrame childCopy
    have h3 := sourceSnapshotShallowDictionary_existingFrame intCopy
    have h4 := sourceSnapshotShallowDictionary_existingFrame forestCopy
    have h5 := sourceUfLinksCapture_existingFrame linkCopy
    have h6 := sourceSnapshotShallowDictionary_existingFrame parentsCopy
    have h7 := sourceSnapshotShallowDictionary_existingFrame typesCopy
    have h8 := sourceSnapshotList_existingFrame countsCopy
    have h9 := allocateOwned_existingObjects returnTuple
    have p2 := existingObjects_trans h1 h2
    have p3 := existingObjects_trans p2 h3
    have p4 := existingObjects_trans p3 h4
    have p5 := existingObjects_trans p4 h5
    have p6 := existingObjects_trans p5 h6
    have p7 := existingObjects_trans p6 h7
    have s8 := existingObjects_trans h8 h9
    have s7 := existingObjects_trans h7 s8
    have s6 := existingObjects_trans h6 s7
    have s5 := existingObjects_trans h5 s6
    have s4 := existingObjects_trans h4 s5
    have s3 := existingObjects_trans h3 s4
    have s2 := existingObjects_trans h2 s3
    have dfsData := sourceDfsSnapshot_contents reads.dfs dfs
    have dfsTuple := sourceDfsSnapshot_tupleContents dfs
    have childData := sourceSnapshotShallowDictionary_contents ((h1 _ _ reads.children).trans reads.children) childCopy
    have intData := sourceSnapshotShallowDictionary_contents ((p2 _ _ reads.intervals).trans reads.intervals) intCopy
    have forestData := sourceSnapshotShallowDictionary_contents ((p3 _ _ reads.forest).trans reads.forest) forestCopy
    have parentData := sourceSnapshotShallowDictionary_contents ((p5 _ _ reads.parents).trans reads.parents) parentsCopy
    have typeData := sourceSnapshotShallowDictionary_contents ((p6 _ _ reads.types).trans reads.types) typesCopy
    have countData := (sourceSnapshotList_contents ((p7 _ _ reads.counts).trans reads.counts) countsCopy).1
    exact ⟨ufDfsSnapshotContents_frame dfsData s2,
      (s2 _ _ dfsTuple).trans dfsTuple,
      (s3 _ _ childData).trans childData,
      (s4 _ _ intData).trans intData,
      (s5 _ _ forestData).trans forestData,
      (s7 _ _ parentData).trans parentData,
      (s8 _ _ typeData).trans typeData,
      (h9 _ _ countData).trans countData⟩

end LNF.Reducible.DfsD3
