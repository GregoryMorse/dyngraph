module

public import LNF.Reducible.SourceRebuildSuffixDebt

public section

/-! Bind positional suffix obligations to actual real-node graph cells and
    propagate them through arbitrary actual finite native scans. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

theorem sourceRebuildNativeNext_semanticSuffixDebt {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {heap after : Heap} {cursor visited localIndex : Nat} {node : V} {index child : Int}
    {previous : List Value}
    (reads : GraphInputReads heap layout none successors)
    (typed : heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (visitedTyped : heap visited = some (.set previous))
    (run : SourceRebuildNextRun none (.reference cursor) localIndex heap (some child) after) :
    after cursor = some (.array [.reference (layout.cell (some node)),.integer (index + 1)]) ∧
    after visited = heap visited ∧ ∀ candidate,
      SourceRebuildSuffixDebt heap visited (encodeNodes layout.label (successors (some node))) index candidate ↔
      (candidate = child ∧ nativeIntSetContains heap (.reference visited) child = some false) ∨
      SourceRebuildSuffixDebt after visited (encodeNodes layout.label (successors (some node))) (index + 1) candidate := by
  exact sourceRebuildNativeNext_suffixDebt typed
    (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) visitedTyped run

theorem sourceRebuildScan_semanticSuffixOutcome {V : Type u}
    {layout : GraphSourceLayout (Option V)} {successors : Option V → List (Option V)}
    {tree children intervals reverse stack visited cursor : Nat} {node : V}
    {time finalTime index : Int} {localIndex : Nat} {before after : OwnedHeap} {previous : List Value}
    (reads : GraphInputReads before.heap layout none successors)
    (typed : before.heap cursor = some (.array [.reference (layout.cell (some node)),.integer index]))
    (visitedTyped : before.heap visited = some (.set previous))
    (run : SourceRebuildScanRun tree children intervals reverse layout.dictionary stack visited none
      (layout.label (some node)) time (.reference cursor) localIndex before finalTime after) :
    (finalTime = time + 1 ∧ ∀ candidate,
      ¬ SourceRebuildSuffixDebt before.heap visited (encodeNodes layout.label (successors (some node))) index candidate) ∨
    (finalTime = time ∧ ∃ child : V, ∃ descentBefore : OwnedHeap, ∃ descentIndex : Int,
      some child ∈ successors (some node) ∧
      descentBefore.heap cursor = some (.array [.reference (layout.cell (some node)),.integer descentIndex]) ∧
      nativeIntSetContains descentBefore.heap (.reference visited) (layout.label (some child)) = some false ∧
      SourceRebuildDescendRun tree children stack (layout.label (some node)) (layout.label (some child))
        (.reference cursor) descentBefore after ∧
      ∀ candidate, SourceRebuildSuffixDebt before.heap visited
        (encodeNodes layout.label (successors (some node))) index candidate ↔
        candidate = layout.label (some child) ∨ SourceRebuildSuffixDebt descentBefore.heap visited
          (encodeNodes layout.label (successors (some node))) descentIndex candidate) := by
  induction run generalizing index with
  | skip next guard tail ih =>
    obtain ⟨nextTyped,frame,split⟩ := sourceRebuildNativeNext_semanticSuffixDebt reads typed visitedTyped next
    have equivalent := sourceRebuildNativeNext_skipDebt
      (values := encodeNodes layout.label (successors (some node))) typed
      (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) visitedTyped next guard
    have nextReads := sourceRebuildNativeNext_semanticGraphReads reads next
    rcases ih nextReads nextTyped (frame.trans visitedTyped) with exited | child
    · refine Or.inl ⟨exited.1,?_⟩
      intro candidate debt
      exact exited.2 candidate ((equivalent candidate).mpr debt)
    · obtain ⟨same,child,descentBefore,descentIndex,member,cursorTyped,unvisited,descend,remaining⟩ := child
      refine Or.inr ⟨same,child,descentBefore,descentIndex,member,cursorTyped,unvisited,descend,?_⟩
      intro candidate
      exact (equivalent candidate).symm.trans (remaining candidate)
  | @child localIndex before after nextHeap child next guard descend =>
    obtain ⟨nextTyped,frame,split⟩ := sourceRebuildNativeNext_semanticSuffixDebt reads typed visitedTyped next
    obtain ⟨decoded,member,label⟩ := sourceRebuildNativeNext_semanticChild (node := node) reads
      (by simp [readSubscript,typed]) next
    have unvisited : nativeIntSetContains before.heap (.reference visited) child = some false := by
      simpa only [nativeIntSetContains,frame] using guard
    refine Or.inr ⟨rfl,decoded,⟨nextHeap,before.owners⟩,index + 1,member,nextTyped,
      by simpa only [label] using guard,by simpa only [label] using descend,?_⟩
    intro candidate
    simpa only [unvisited,and_true,label] using split candidate
  | exhausted next clock =>
    exact Or.inl ⟨rfl,sourceRebuildNativeNext_exhaustedDebt typed
      (by simp [sourceRebuildIterable,reads.sets (some node) (by simp)]) next⟩

end LNF.Reducible.DfsD3
