module

public import LNF.Reducible.SourceDfsSnapshotListData

public section

/-! All six literal snapshot fields in source evaluation order. BEFORE reads
    describe native input data, never a correct returned snapshot certificate.
    Every captured payload/order is derived through SAME produced heaps. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure DfsSnapshotPayload where
  children : Int → Option (List Value)
  childOrder : List Int
  parents : Int → Option Value
  parentOrder : List Int
  roots : List Value
  level : Option ((Int → Option Value) × List Int)
  intervals : Int → Option (List Value)
  intervalOrder : List Int
  reverse : Int → Option Value
  reverseOrder : List Int

@[expose] def SnapshotLevelReads (heap : Heap) (tree : Nat) : Option ((Int → Option Value) × List Int) → Prop
  | none => readAttribute heap (.reference tree) "use_depth" = some (.boolean false)
  | some (entries, order) => readAttribute heap (.reference tree) "use_depth" = some (.boolean true) ∧
      ∃ address, readAttribute heap (.reference tree) "level" = some (.reference address) ∧ heap address = some (.dictionary entries order)

@[expose] def SnapshotLevelContents (heap : Heap) (value : Value) : Option ((Int → Option Value) × List Int) → Prop
  | none => value = .none
  | some (entries, order) => ∃ address, value = .reference address ∧ heap address = some (.dictionary entries order)

inductive SourceSnapshotLevelRun (tree : Nat) (before : OwnedHeap) : Value → OwnedHeap → Prop where
  | skipped (flag : readAttribute before.heap (.reference tree) "use_depth" = some (.boolean false)) :
      SourceSnapshotLevelRun tree before .none before
  | enabled {source target : Nat} {after : OwnedHeap}
      (flag : readAttribute before.heap (.reference tree) "use_depth" = some (.boolean true))
      (field : readAttribute before.heap (.reference tree) "level" = some (.reference source))
      (copy : SourceSnapshotShallowDictionaryRun source target before after) :
      SourceSnapshotLevelRun tree before (.reference target) after

theorem sourceSnapshotLevel_existingFrame {before after : OwnedHeap} {tree : Nat} {value : Value}
    (run : SourceSnapshotLevelRun tree before value after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | skipped => exact fun _ _ _ => rfl
  | enabled flag field copy => exact sourceSnapshotShallowDictionary_existingFrame copy

theorem snapshotLevelReads_frame {heap after : Heap} {tree : Nat} {entries : String → Option Value} {order : List String}
    {level : Option ((Int → Option Value) × List Int)} (typed : heap tree = some (.attributes entries order))
    (reads : SnapshotLevelReads heap tree level) (frame : ExistingObjectFrame heap after) : SnapshotLevelReads after tree level := by
  cases level with
  | none => exact (existingObjects_attribute frame typed "use_depth").trans reads
  | some payload =>
    cases payload with
    | mk values keys =>
      obtain ⟨flag, address, field, dictionary⟩ := reads
      exact ⟨(existingObjects_attribute frame typed "use_depth").trans flag, address,
        (existingObjects_attribute frame typed "level").trans field, (frame _ _ dictionary).trans dictionary⟩

theorem snapshotLevelContents_frame {heap after : Heap} {value : Value} {level : Option ((Int → Option Value) × List Int)}
    (contents : SnapshotLevelContents heap value level) (frame : ExistingObjectFrame heap after) :
    SnapshotLevelContents after value level := by
  cases level with
  | none => exact contents
  | some payload =>
    cases payload with
    | mk values keys =>
      obtain ⟨address, reference, typed⟩ := contents
      exact ⟨address, reference, (frame _ _ typed).trans typed⟩

theorem sourceSnapshotLevel_contents {before after : OwnedHeap} {tree : Nat} {value : Value}
    {level : Option ((Int → Option Value) × List Int)} (reads : SnapshotLevelReads before.heap tree level)
    (run : SourceSnapshotLevelRun tree before value after) : SnapshotLevelContents after.heap value level := by
  cases level with
  | none =>
    cases run with
    | skipped => rfl
    | enabled flag field copy => have impossible := Option.some.inj (flag.symm.trans reads); cases impossible
  | some payload =>
    cases payload with
    | mk values keys =>
      obtain ⟨flagRead, address, fieldRead, typed⟩ := reads
      cases run with
      | skipped flag => have impossible := Option.some.inj (flag.symm.trans flagRead); cases impossible
      | @enabled source target copied flag field copy =>
        have same : source = address := Value.reference.inj (Option.some.inj (field.symm.trans fieldRead))
        subst source
        exact ⟨target, rfl, sourceSnapshotShallowDictionary_contents typed copy⟩

structure DfsSnapshotReads (heap : Heap) (tree children intervals reverse : Nat) (data : DfsSnapshotPayload) : Prop where
  treeTyped : ∃ entries order, heap tree = some (.attributes entries order)
  childrenData : SnapshotDictionaryLists heap children data.children data.childOrder
  childKeysUnique : data.childOrder.Nodup
  childKeysComplete : ∀ key, data.children key ≠ none → key ∈ data.childOrder
  parentsData : ∃ address, readAttribute heap (.reference tree) "pred" = some (.reference address) ∧
    heap address = some (.dictionary data.parents data.parentOrder)
  rootsData : ∃ address, readAttribute heap (.reference tree) "root_succ" = some (.reference address) ∧ heap address = some (.array data.roots)
  levelData : SnapshotLevelReads heap tree data.level
  intervalData : SnapshotDictionaryLists heap intervals data.intervals data.intervalOrder
  intervalKeysUnique : data.intervalOrder.Nodup
  intervalKeysComplete : ∀ key, data.intervals key ≠ none → key ∈ data.intervalOrder
  reverseData : heap reverse = some (.dictionary data.reverse data.reverseOrder)

structure DfsSnapshotContents (heap : Heap) (snapshot : DfsRestoreInputs) (data : DfsSnapshotPayload) : Prop where
  children : SnapshotDictionaryLists heap snapshot.children data.children data.childOrder
  parents : heap snapshot.parents = some (.dictionary data.parents data.parentOrder)
  roots : heap snapshot.roots = some (.array data.roots)
  level : SnapshotLevelContents heap snapshot.level data.level
  intervals : SnapshotDictionaryLists heap snapshot.intervals data.intervals data.intervalOrder
  reverse : heap snapshot.reverse = some (.dictionary data.reverse data.reverseOrder)

@[expose] def snapshotTupleValues (snapshot : DfsRestoreInputs) : List Value :=
  [.reference snapshot.children, .reference snapshot.parents, .reference snapshot.roots,
    snapshot.level, .reference snapshot.intervals, .reference snapshot.reverse]

inductive SourceDfsSnapshotRun (tree children intervals reverse : Nat) (before : OwnedHeap) : DfsRestoreInputs → Nat → OwnedHeap → Prop where
  | snapshot {childCopied parentCopied rootCopied leveled intervalCopied reverseCopied after : OwnedHeap}
      {snapshot : DfsRestoreInputs} {parentSource rootSource tuple : Nat}
      (childField : readAttribute before.heap (.reference tree) "succ" = some (.reference children))
      (child : SourceListComprehensionRun children snapshot.children (fun _ => .privateStorage 33) before childCopied)
      (parentField : readAttribute childCopied.heap (.reference tree) "pred" = some (.reference parentSource))
      (parent : SourceSnapshotShallowDictionaryRun parentSource snapshot.parents childCopied parentCopied)
      (rootField : readAttribute parentCopied.heap (.reference tree) "root_succ" = some (.reference rootSource))
      (roots : SourceSnapshotListRun rootSource snapshot.roots parentCopied rootCopied)
      (level : SourceSnapshotLevelRun tree rootCopied snapshot.level leveled)
      (clock : SourceListComprehensionRun intervals snapshot.intervals (fun _ => .privateStorage 34) leveled intervalCopied)
      (rev : SourceSnapshotShallowDictionaryRun reverse snapshot.reverse intervalCopied reverseCopied)
      (returnTuple : allocateOwned reverseCopied tuple (.privateStorage 32) (.array (snapshotTupleValues snapshot)) = some after) :
      SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after

theorem sourceDfsSnapshot_existingFrame {before after : OwnedHeap} {tree children intervals reverse tuple : Nat} {snapshot : DfsRestoreInputs}
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | snapshot childField child parentField parent rootField roots level clock rev returnTuple =>
    exact existingObjects_trans (sourceListComprehension_existingFrame child)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame parent)
        (existingObjects_trans (sourceSnapshotList_existingFrame roots)
          (existingObjects_trans (sourceSnapshotLevel_existingFrame level)
            (existingObjects_trans (sourceListComprehension_existingFrame clock)
              (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame rev) (allocateOwned_existingObjects returnTuple))))))

theorem sourceDfsSnapshot_tupleContents {before after : OwnedHeap} {tree children intervals reverse tuple : Nat} {snapshot : DfsRestoreInputs}
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) :
    after.heap tuple = some (.array (snapshotTupleValues snapshot)) := by
  cases run with
  | snapshot childField child parentField parent rootField roots level clock rev returnTuple => exact (allocateOwned_new_role returnTuple).2

theorem sourceDfsSnapshot_contents {before after : OwnedHeap} {tree children intervals reverse tuple : Nat}
    {snapshot : DfsRestoreInputs} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceDfsSnapshotRun tree children intervals reverse before snapshot tuple after) : DfsSnapshotContents after.heap snapshot data := by
  cases run with
  | snapshot childField child parentField parent rootField roots level clock rev returnTuple =>
    obtain ⟨treeEntries, treeOrder, treeTyped⟩ := reads.treeTyped
    have h1 := sourceListComprehension_existingFrame child
    have h2 := sourceSnapshotShallowDictionary_existingFrame parent
    have h3 := sourceSnapshotList_existingFrame roots
    have h4 := sourceSnapshotLevel_existingFrame level
    have h5 := sourceListComprehension_existingFrame clock
    have h6 := sourceSnapshotShallowDictionary_existingFrame rev
    have h7 := allocateOwned_existingObjects returnTuple
    have h12 := existingObjects_trans h1 h2
    have h123 := existingObjects_trans h12 h3
    have h1234 := existingObjects_trans h123 h4
    have h12345 := existingObjects_trans h1234 h5
    have childData := sourceListComprehension_data reads.childrenData reads.childKeysUnique reads.childKeysComplete child
    obtain ⟨parentAddress, parentRead, parentTyped⟩ := reads.parentsData
    have parentSame := Value.reference.inj (Option.some.inj (parentField.symm.trans
      ((existingObjects_attribute h1 treeTyped "pred").trans parentRead)))
    have parentCurrent := (h1 _ _ parentTyped).trans parentTyped
    rw [← parentSame] at parentCurrent
    have parentData := sourceSnapshotShallowDictionary_contents parentCurrent parent
    obtain ⟨rootAddress, rootRead, rootTyped⟩ := reads.rootsData
    have rootSame := Value.reference.inj (Option.some.inj (rootField.symm.trans
      ((existingObjects_attribute h12 treeTyped "root_succ").trans rootRead)))
    have rootCurrent := (h12 _ _ rootTyped).trans rootTyped
    rw [← rootSame] at rootCurrent
    have rootData := (sourceSnapshotList_contents rootCurrent roots).1
    have levelData := sourceSnapshotLevel_contents (snapshotLevelReads_frame treeTyped reads.levelData h123) level
    have clockData := sourceListComprehension_data (snapshotDictionaryLists_existingFrame reads.intervalData h1234)
      reads.intervalKeysUnique reads.intervalKeysComplete clock
    have reverseData := sourceSnapshotShallowDictionary_contents ((h12345 _ _ reads.reverseData).trans reads.reverseData) rev
    have late6 := existingObjects_trans h6 h7
    have late5 := existingObjects_trans h5 late6
    have late4 := existingObjects_trans h4 late5
    have late3 := existingObjects_trans h3 late4
    have late2 := existingObjects_trans h2 late3
    exact ⟨snapshotDictionaryLists_existingFrame childData late2, (late3 _ _ parentData).trans parentData,
      (late4 _ _ rootData).trans rootData, snapshotLevelContents_frame levelData late5,
      snapshotDictionaryLists_existingFrame clockData late6, (h7 _ _ reverseData).trans reverseData⟩

end LNF.Reducible.DfsD3
