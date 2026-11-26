module

public import LNF.Reducible.SourceRebuildSemanticSources
import LNF.Reducible.SourceDeletionIteratorDecoding

public section

/-! Native iterator advancement and real-child decoding through actual scan
    skips. No returned graph, cursor or semantic-child premise is supplied. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem arrayMutation_semanticGraphReads {N : Type u} {heap after : Heap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    (reads : GraphInputReads heap layout root successors) (run : ArrayMutation heap after) :
    GraphInputReads after layout root successors := by
  obtain ⟨entries,order,typed⟩ := reads.dictionary
  have dictionary := arrayMutation_dictionary _ _ run _ _ _ typed
  refine ⟨⟨entries,order,dictionary.trans typed⟩,?_,?_,reads.realChildren⟩
  · intro node real
    simpa only [readSubscript,dictionary] using reads.cellRead node real
  · intro node real
    cases run with
    | change array =>
      rw [replaceObject_other _ _ _ _ (by
        intro same
        have set := reads.sets node real
        rw [same,array] at set
        cases set)]
      exact reads.sets node real

theorem sourceRebuildNativeNext_semanticGraphReads {N : Type u} {heap after : Heap}
    {layout : GraphSourceLayout N} {root : N} {successors : N → List N}
    {cursor : Value} {localIndex : Nat} {result : Option Int}
    (reads : GraphInputReads heap layout root successors)
    (run : SourceRebuildNextRun none cursor localIndex heap result after) :
    GraphInputReads after layout root successors := by
  cases run with
  | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    exact arrayMutation_semanticGraphReads reads (arraySet_mutation advance)
  | nativeDone => exact reads
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildNativeNext_semanticChild {V : Type u} {heap after : Heap}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {cursor : Value} {localIndex : Nat} {node : V} {nativeChild : Int}
    (reads : GraphInputReads heap layout none successors)
    (source : readSubscript heap cursor (.integer 0) = some (.reference (layout.cell (some node))))
    (run : SourceRebuildNextRun none cursor localIndex heap (some nativeChild) after) :
    ∃ child : V, some child ∈ successors (some node) ∧ layout.label (some child) = nativeChild := by
  have zero : SourceRebuildNextRun none cursor 0 heap (some nativeChild) after := by
    cases run with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact .nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance
    | sortedYield mode => cases mode
  obtain ⟨decoded,member,label⟩ := sourceRebuildNativeNext_decoded
    (label := layout.label) (nodes := successors (some node)) source
    (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) zero
  cases decoded with
  | none => exact False.elim (reads.realChildren (some node) (by simp) none member rfl)
  | some child => exact ⟨child,member,label⟩

theorem sourceRebuildNativeNext_cursorContents {heap after : Heap} {address : Nat}
    {receiver : Value} {index : Int} {localIndex : Nat} {result : Option Int}
    (typed : heap address = some (.array [receiver,.integer index]))
    (run : SourceRebuildNextRun none (.reference address) localIndex heap result after) :
    after address = some (.array [receiver,.integer (if result = none then index else index + 1)]) := by
  cases run with
  | @nativeYield source currentIndex nativeNode values after mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
    have same : currentIndex = index := by
      exact Value.integer.inj (Option.some.inj (by simpa [readSubscript,typed] using indexRead)).symm
    subst currentIndex
    rw [arraySet_result typed advance]
    simp [replaceObject]
  | nativeDone => simpa using typed
  | sortedYield mode => cases mode
  | sortedDone mode => cases mode

theorem sourceRebuildScan_nativeSemanticChild {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited address : Nat} {node : V}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap}
    (reads : GraphInputReads before.heap layout none successors)
    (typed : before.heap address = some (.array [.reference (layout.cell (some node)),.integer index]))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference address) localIndex before finalTime after) :
    finalTime = time + 1 ∨ ∃ child : V, ∃ descentBefore : OwnedHeap,
      some child ∈ successors (some node) ∧
      nativeIntSetContains descentBefore.heap (.reference visited) (layout.label (some child)) = some false ∧
      SourceRebuildDescendRun tree children stack (layout.label (some node)) (layout.label (some child))
        (.reference address) descentBefore after := by
  induction run generalizing index with
  | skip next guard tail ih =>
    have nextReads := sourceRebuildNativeNext_semanticGraphReads reads next
    have nextTyped := sourceRebuildNativeNext_cursorContents typed next
    exact ih nextReads (by simpa using nextTyped)
  | @child localIndex before after nextHeap child next guard descend =>
    obtain ⟨decoded,member,label⟩ := sourceRebuildNativeNext_semanticChild (node := node) reads
      (by simp [readSubscript,typed]) next
    exact Or.inr ⟨decoded,⟨nextHeap,before.owners⟩,member,by simpa only [label] using guard,
      by simpa only [label] using descend⟩
  | exhausted next clock => exact Or.inl rfl

end LNF.Reducible.DfsD3
