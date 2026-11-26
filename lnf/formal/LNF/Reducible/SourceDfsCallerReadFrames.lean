module

public import LNF.Reducible.SourceDfsGraphDeletionFrame

public section

/-! Actual caller edge methods change sets only. Ordinary six-field DFS reads
    consist of attributes/dictionaries/arrays and therefore transport through
    those operations without an after-data or current interface certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

@[expose] def NonSetObject : Object → Prop
  | .set _ => False
  | _ => True

@[expose] def NonSetHeapFrame (before after : Heap) : Prop :=
  ∀ address object, before address = some object → NonSetObject object → after address = before address

theorem sourceNativeGraphSetRun_nonSetFrame {method : NativeGraphSetMethod} {heap after : Heap}
    {receiver : Value} {value : Int} (run : SourceNativeGraphSetRun method heap receiver value after) : NonSetHeapFrame heap after := by
  rcases sourceNativeGraphSetRun_primitive run with same | mutation
  · rw [same]
    exact fun _ _ _ _ => rfl
  · cases mutation with
    | @change cell previous current actual =>
      intro address object typed nonSet
      have different : address ≠ cell := by
        intro same
        rw [same] at typed
        have setObject : object = .set previous := Option.some.inj (typed.symm.trans actual)
        rw [setObject] at nonSet
        exact nonSet
      exact replaceObject_other _ _ _ _ different

theorem sourceCallerEdgeRun_nonSetFrame {before after : OwnedHeap} {method : NativeGraphSetMethod}
    {succ pred : Nat} {x y : Int} (run : SourceCallerEdgeRun method succ pred x y before after) : NonSetHeapFrame before.heap after.heap := by
  cases run with
  | edit successorRead successorCall predecessorRead predecessorCall =>
    have first := sourceNativeGraphSetRun_nonSetFrame successorCall
    have second := sourceNativeGraphSetRun_nonSetFrame predecessorCall
    intro address object typed nonSet
    exact (second _ _ ((first _ _ typed nonSet).trans typed) nonSet).trans (first _ _ typed nonSet)

theorem snapshotDictionaryLists_nonSetFrame {heap after : Heap} {address : Nat}
    {data : Int → Option (List Value)} {order : List Int}
    (view : SnapshotDictionaryLists heap address data order) (frame : NonSetHeapFrame heap after) :
    SnapshotDictionaryLists after address data order := by
  apply snapshotDictionaryLists_ofRaw ((frame _ _ view.typed trivial).trans view.typed) view.absent
  intro key value read
  obtain ⟨cell, values, reference, typed, actual⟩ := view.cells key value read
  exact ⟨cell, values, reference, (frame _ _ typed trivial).trans typed, actual⟩

theorem snapshotLevelReads_nonSetFrame {heap after : Heap} {tree : Nat} {entries : String → Option Value} {order : List String}
    {level : Option ((Int → Option Value) × List Int)} (typed : heap tree = some (.attributes entries order))
    (reads : SnapshotLevelReads heap tree level) (frame : NonSetHeapFrame heap after) : SnapshotLevelReads after tree level := by
  have treeFrame := frame _ _ typed trivial
  have attributeRead : ∀ name, readAttribute after (.reference tree) name = readAttribute heap (.reference tree) name := by
    intro name
    simp only [readAttribute, treeFrame]
  cases level with
  | none => exact (attributeRead "use_depth").trans reads
  | some payload =>
    cases payload with
    | mk values keys =>
      obtain ⟨flag, address, field, dictionary⟩ := reads
      exact ⟨(attributeRead "use_depth").trans flag, address,
        (attributeRead "level").trans field, (frame _ _ dictionary trivial).trans dictionary⟩

theorem dfsSnapshotReads_nonSetFrame {heap after : Heap} {tree children intervals reverse : Nat} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads heap tree children intervals reverse data) (frame : NonSetHeapFrame heap after) :
    DfsSnapshotReads after tree children intervals reverse data := by
  obtain ⟨entries, order, typed⟩ := reads.treeTyped
  have treeFrame := frame _ _ typed trivial
  have attributeRead : ∀ name, readAttribute after (.reference tree) name = readAttribute heap (.reference tree) name := by
    intro name
    simp only [readAttribute, treeFrame]
  obtain ⟨parent, parentRead, parentTyped⟩ := reads.parentsData
  obtain ⟨roots, rootRead, rootTyped⟩ := reads.rootsData
  exact ⟨⟨entries, order, treeFrame.trans typed⟩, snapshotDictionaryLists_nonSetFrame reads.childrenData frame,
    reads.childKeysUnique, reads.childKeysComplete,
    ⟨parent, (attributeRead "pred").trans parentRead, (frame _ _ parentTyped trivial).trans parentTyped⟩,
    ⟨roots, (attributeRead "root_succ").trans rootRead, (frame _ _ rootTyped trivial).trans rootTyped⟩,
    snapshotLevelReads_nonSetFrame typed reads.levelData frame,
    snapshotDictionaryLists_nonSetFrame reads.intervalData frame, reads.intervalKeysUnique, reads.intervalKeysComplete,
    (frame _ _ reads.reverseData trivial).trans reads.reverseData⟩

theorem sourceCallerEdgeRun_dfsReads {before after : OwnedHeap} {method : NativeGraphSetMethod}
    {succ pred tree children intervals reverse : Nat} {x y : Int} {data : DfsSnapshotPayload}
    (reads : DfsSnapshotReads before.heap tree children intervals reverse data)
    (run : SourceCallerEdgeRun method succ pred x y before after) : DfsSnapshotReads after.heap tree children intervals reverse data :=
  dfsSnapshotReads_nonSetFrame reads (sourceCallerEdgeRun_nonSetFrame run)

theorem sourceCallerEdgeRun_owners {before after : OwnedHeap} {method : NativeGraphSetMethod} {succ pred : Nat} {x y : Int}
    (run : SourceCallerEdgeRun method succ pred x y before after) : after.owners = before.owners := by
  cases run
  rfl

end LNF.Reducible.DfsD3
