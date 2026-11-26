module

public import LNF.Reducible.SourceCallerConstructedParentPostStrict

public section

/-! Concrete parent reads along the suspended stack establish ancestry of the
active row. Unfinished-row coverage converts this into the entry frontier. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
open ReducibleFlow.Formal

@[expose] def sourceRebuildParentReadEdge (heap : Heap) (parents : Nat) (source target : Int) : Prop :=
  readSubscript heap (.reference parents) (.integer target) = some (.integer source)

theorem sourceRebuildParentReadReach_frame {heap after : Heap} {parents : Nat} {a b : Int}
    (walk : Reach (sourceRebuildParentReadEdge heap parents) a b)
    (frame : after parents = heap parents) :
    Reach (sourceRebuildParentReadEdge after parents) a b := by
  induction walk with
  | refl => exact .refl
  | tail history edge ih =>
    exact .tail ih (by simpa only [sourceRebuildParentReadEdge,readSubscript,frame] using edge)

theorem sourceRebuildPendingParentChainFrom_toActive {heap : Heap} {parents : Nat}
    {rows : List RebuildPendingRow} {initial node : Int}
    (chain : SourceRebuildPendingParentChainFrom heap parents (.integer initial) rows)
    (activeParent : readSubscript heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom (.integer initial) rows)) :
    Reach (sourceRebuildParentReadEdge heap parents) initial node := by
  induction rows generalizing initial with
  | nil => exact .tail .refl activeParent
  | cons row rest ih =>
    have first : Reach (sourceRebuildParentReadEdge heap parents) initial row.2.1 := .tail .refl chain.1
    exact reach_trans first (ih chain.2 activeParent)

theorem sourceRebuildPendingParentChain_rowAncestor {heap : Heap} {parents : Nat}
    {rows : List RebuildPendingRow} {initial : Value} {node : Int} {row : RebuildPendingRow}
    (chain : SourceRebuildPendingParentChainFrom heap parents initial rows)
    (activeParent : readSubscript heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom initial rows))
    (member : row ∈ rows) :
    Reach (sourceRebuildParentReadEdge heap parents) row.2.1 node := by
  induction rows generalizing initial with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same | member
    · subst row
      exact sourceRebuildPendingParentChainFrom_toActive chain.2 activeParent
    · exact ih chain.2 activeParent member

theorem sourceRebuildPendingParentChain_openAncestor {heap : Heap} {parents intervals : Nat}
    {rows : List RebuildPendingRow} {node : Int}
    (chain : SourceRebuildPendingParentChain heap parents rows)
    (activeParent : readSubscript heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none rows))
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate) :
    ∀ candidate, SourceRebuildUnfinishedPost heap intervals candidate →
      Reach (sourceRebuildParentReadEdge heap parents) candidate node := by
  intro candidate unfinished
  rcases coverage candidate unfinished with same | ⟨row,member,label⟩
  · subst candidate
    exact .refl
  · simpa only [label] using sourceRebuildPendingParentChain_rowAncestor chain activeParent member

theorem sourceRebuildEnterClock_openAncestorChain {before after : OwnedHeap}
    {tree children intervals reverse graph parents visited : Nat} {node time : Int}
    {rows : List RebuildPendingRow}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (visitedOwned : before.owners visited = some privateVisitedRole)
    (chain : SourceRebuildPendingParentChain before.heap parents rows)
    (activeParent : readSubscript before.heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none rows))
    (coverage : ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      candidate = node ∨ ∃ row ∈ rows, row.2.1 = candidate)
    (run : SourceRebuildEnterClockRun intervals reverse visited node time before after) :
    ∀ candidate, SourceRebuildUnfinishedPost before.heap intervals candidate →
      Reach (sourceRebuildParentReadEdge after.heap parents) candidate node := by
  have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
  have treeFrame := sourceRebuildEnterClock_ownedTreeFrame storage visitedOwned run
  intro candidate unfinished
  exact sourceRebuildParentReadReach_frame
    (sourceRebuildPendingParentChain_openAncestor chain activeParent coverage candidate unfinished)
    (treeFrame parents .parentDictionary parentOwned rfl).1

end LNF.Reducible.DfsD3
