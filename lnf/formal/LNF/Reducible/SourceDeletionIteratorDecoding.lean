module

public import LNF.Reducible.SourceDeletionPhaseTreeFrames

public section

/-! Decode actual iterator values from ordinary BEFORE graph/child/root/reverse
    contents. No future yielded-node certificate or unchanged after heap. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem sourceRebuildIterable_encoded_member {heap : Heap} {receiver : Value} {label : N → Int}
    {nodes : List N} {values : List Value} {index : Nat} {node : Int}
    (contents : sourceRebuildIterable heap receiver = some (encodeNodes label nodes))
    (read : sourceRebuildIterable heap receiver = some values)
    (yieldRead : values[index]? = some (.integer node)) : ∃ decoded ∈ nodes, label decoded = node := by
  have same : values = encodeNodes label nodes := Option.some.inj (read.symm.trans contents)
  have member : .integer node ∈ encodeNodes label nodes := by simpa [same] using List.mem_of_getElem? yieldRead
  obtain ⟨decoded,member,equal⟩ := List.mem_map.mp member
  exact ⟨decoded,member,Value.integer.inj equal⟩

theorem sourceDeletionIteratorSource_native_contents {state : OwnedHeap} {layout : ChildLayout N}
    {root node : N} {tree : HybridTree N} {graph reverse vc roots : Nat} {graphCells : N → Nat}
    {successors : N → List N} {rootNodes : List N} {candidates : Bool} {receiver : Value}
    (children : ChildMemory state.owners state.heap layout (encodedChildren layout tree.children))
    (graphReads : GraphInputReads state.heap ⟨layout.label,layout.label_injective,graph,graphCells⟩ root successors)
    (rootRead : readAttribute state.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (rootsRead : readAttribute state.heap (.reference layout.tree) "root_succ" = some (.reference roots))
    (rootsTyped : state.heap roots = some (.array (encodeNodes layout.label rootNodes)))
    (source : deletionIteratorSource candidates state.heap layout.tree graph reverse vc (layout.label node) = some (receiver,false)) :
    ∃ nodes : List N, sourceRebuildIterable state.heap receiver = some (encodeNodes layout.label nodes) := by
  have rootValue : deletionRootInt state.heap layout.tree = some (layout.label root) := by simp [deletionRootInt,rootRead]
  have graphCase (different : node ≠ root) :
      readSubscript state.heap (.reference graph) (.integer (layout.label node)) = some (.reference (graphCells node)) ∧
      sourceRebuildIterable state.heap (.reference (graphCells node)) = some (encodeNodes layout.label (successors node)) := by
    exact ⟨graphReads.cellRead node different,by simp [sourceRebuildIterable,graphReads.sets node different]⟩
  have childCase : deletionTreeChildReceiver state.heap layout.tree (layout.label node) = some (.reference (layout.cell node)) := by
    simp [deletionTreeChildReceiver,children.fieldRead,children.cellRead node]
  cases candidates with
  | true =>
    by_cases same : node = root
    · simp [deletionIteratorSource,rootValue,same] at source
    · have different : layout.label node ≠ layout.label root := fun equal => same (layout.label_injective equal)
      have reads := graphCase same
      simp [deletionIteratorSource,rootValue,different,reads.1] at source
      subst receiver
      exact ⟨successors node,reads.2⟩
  | false =>
    cases member : nativeIntSetContains state.heap (.reference vc) (layout.label node) with
    | none => simp [deletionIteratorSource,member] at source
    | some included =>
      by_cases same : node = root
      · subst node
        simp [deletionIteratorSource,member,rootValue,rootsRead] at source
        subst receiver
        exact ⟨rootNodes,by simp [sourceRebuildIterable,rootsTyped]⟩
      · have different : layout.label node ≠ layout.label root := fun equal => same (layout.label_injective equal)
        cases included with
        | true =>
          have reads := graphCase same
          simp [deletionIteratorSource,member,rootValue,different,reads.1] at source
          subst receiver
          exact ⟨successors node,reads.2⟩
        | false =>
          simp [deletionIteratorSource,member,rootValue,different,childCase] at source
          subst receiver
          exact ⟨tree.children node,by simpa [sourceRebuildIterable,children.arrays node,encodedChildren,encodeNodes]⟩

theorem sourceRebuildNativeNext_decoded {heap after : Heap} {cursor receiver : Value} {label : N → Int}
    {nodes : List N} {node : Int}
    (source : readSubscript heap cursor (.integer 0) = some receiver)
    (contents : sourceRebuildIterable heap receiver = some (encodeNodes label nodes))
    (run : SourceRebuildNextRun none cursor 0 heap (some node) after) : ∃ decoded ∈ nodes, label decoded = node := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    have same := Option.some.inj (sourceRead.symm.trans source)
    subst receiver
    exact sourceRebuildIterable_encoded_member contents valuesRead yieldRead
  | sortedYield mode => cases mode

@[expose] def ReverseNodeLabels (heap : Heap) (reverse : Nat) (label : N → Int) : Prop :=
  ∀ key node, readSubscript heap (.reference reverse) (.integer key) = some (.integer node) → ∃ decoded, label decoded = node

theorem deletionReverseScan_decoded {heap : Heap} {intervals reverse : Nat} {label : N → Int}
    {keys : List Int} {index nextIndex : Nat} {node : Int}
    (labels : ReverseNodeLabels heap reverse label)
    (run : deletionReverseScan heap intervals reverse keys index = some (some node,nextIndex)) : ∃ decoded, label decoded = node := by
  induction keys generalizing index with
  | nil => simp [deletionReverseScan] at run
  | cons key rest ih =>
    cases read : readSubscript heap (.reference reverse) (.integer key) with
    | none => simp [deletionReverseScan,read] at run
    | some value =>
      cases value <;> simp [deletionReverseScan,read] at run
      rename_i current
      cases preRead : deletionSlotInt heap intervals current 0 with
      | none => simp [preRead] at run
      | some pre =>
        by_cases same : key = pre
        · have equal : current = node := by simpa [preRead,same,read] using congrArg (fun value => value.map Prod.fst) run
          subst current
          exact labels key node read
        · exact ih (by simpa [preRead,same] using run)

theorem sourceDeletionNext_decoded {heap after : Heap} {intervals reverse : Nat} {cursor : Value} {node : Int} {label : N → Int}
    (nativeContents : readSubscript heap cursor (.integer 2) = some (.boolean false) → ∀ receiver, readSubscript heap cursor (.integer 0) = some receiver →
      ∃ nodes : List N, sourceRebuildIterable heap receiver = some (encodeNodes label nodes))
    (reverseLabels : ReverseNodeLabels heap reverse label)
    (run : SourceDeletionNextRun intervals reverse cursor heap (some node) after) : ∃ decoded, label decoded = node := by
  cases run with
  | native mode nextRead =>
    cases nextRead with
    | nativeYield order sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      obtain ⟨nodes,contents⟩ := nativeContents mode _ sourceRead
      obtain ⟨decoded,member,equal⟩ := sourceRebuildIterable_encoded_member contents valuesRead yieldRead
      exact ⟨decoded,equal⟩
    | sortedYield mode => cases mode
  | reverseKeys mode source indexRead nonnegative typed scan advance => exact deletionReverseScan_decoded reverseLabels scan

end LNF.Reducible.DfsD3
