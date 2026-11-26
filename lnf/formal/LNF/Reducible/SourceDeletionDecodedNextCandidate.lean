module

public import LNF.Reducible.SourceDeletionDecodedFrameStack

public section

/-! Join actual current u/iter reads, yielded child, candidate reparenting and
    fresh child-frame labels. AFTER hierarchy/labels are results. Current
    semantic cursor contents are BEFORE inputs derived at iterator allocation;
    full interleaved legal-history transport is explicitly separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u
variable {N : Type u}

theorem deletionDecodedFrameMemory_read {state : OwnedHeap} {label : N → Int} {frames : List Nat} {frame : Nat} {raw : Int}
    (memory : DeletionDecodedFrameMemory state label frames) (member : frame ∈ frames)
    (read : stringKeyRead state.heap (.reference frame) "u" = some (.integer raw)) : ∃ node : N, label node = raw := by
  obtain ⟨node,actual⟩ := memory.nodes frame member
  exact ⟨node,Value.integer.inj (Option.some.inj (actual.symm.trans read))⟩

theorem sourceDeletionDecodedNextCandidate [DecidableEq N] {before after : OwnedHeap} {advanced : Heap} {layout : ChildLayout N}
    {parents intervals reverse graph ci vc visited stack frame : Nat} {root : N} {tree : HybridTree N}
    {frames : List Nat} {cursor : Value} {node child : Int} {newFrame : Option Nat}
    (storage : MaintainedBackendStorage before layout.tree layout.dictionary intervals reverse graph)
    (hierarchy : GraphHierarchy before layout parents root tree)
    (rootRead : readAttribute before.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)))
    (memory : DeletionDecodedFrameMemory before layout.label frames) (member : frame ∈ frames)
    (nodeRead : stringKeyRead before.heap (.reference frame) "u" = some (.integer node))
    (iteratorRead : stringKeyRead before.heap (.reference frame) "iter" = some cursor)
    (cursorMemory : DeletionCursorDecoding before.heap cursor layout.label reverse)
    (stackOwned : before.owners stack = some (.privateStorage 22))
    (next : SourceDeletionNextRun intervals reverse cursor before.heap (some child) advanced)
    (candidate : SourceDeletionCandidateRun layout.tree intervals reverse graph ci vc visited stack frame node child
      ⟨advanced,before.owners⟩ newFrame after) :
    ∃ sourceNode childNode : N, layout.label sourceNode = node ∧ layout.label childNode = child ∧
      ∃ result : HybridTree N, GraphHierarchy after layout parents root result ∧
        DeletionDecodedFrameMemory after layout.label (newFrame.elim frames (fun address => address :: frames)) ∧
        readAttribute after.heap (.reference layout.tree) "virtual_root" = some (.integer (layout.label root)) := by
  obtain ⟨sourceNode,sourceLabel⟩ := deletionDecodedFrameMemory_read memory member nodeRead
  have cursorOwner : ∀ address, cursor = .reference address → before.owners address = some (.privateStorage 21) :=
    fun address reference => memory.cursors.iterators frame member address (by simpa [reference] using iteratorRead)
  have actualCandidate : SourceDeletionCandidateRun layout.tree intervals reverse graph ci vc visited stack frame
      (layout.label sourceNode) child ⟨advanced,before.owners⟩ newFrame after := by simpa [sourceLabel] using candidate
  obtain ⟨childNode,childLabel,result,resultHierarchy,resultRoot⟩ := sourceDeletionNextCandidate_hierarchy storage hierarchy rootRead cursorMemory cursorOwner (memory.cursors.owned frame member) stackOwned next actualCandidate
  have history := sourceDeletionNext_history (tree := layout.tree) (children := layout.dictionary) (graph := graph) next
  have currentMemory := deletionFrameDecodedMemory_primitives storage memory history
  have decodedCandidate : SourceDeletionCandidateRun layout.tree intervals reverse graph ci vc visited stack frame
      node (layout.label childNode) ⟨advanced,before.owners⟩ newFrame after := by simpa [childLabel] using candidate
  have resultMemory := sourceDeletionCandidate_decodedMemory (maintainedHistory_projection storage history) currentMemory member decodedCandidate
  exact ⟨sourceNode,childNode,sourceLabel,childLabel,result,resultHierarchy,resultMemory,resultRoot⟩

end LNF.Reducible.DfsD3
