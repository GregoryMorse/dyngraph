module

public import LNF.Reducible.SourceWholeRebuildParentChain
public import LNF.Reducible.SourceRebuildScanOpenRows
public import LNF.Reducible.SourceRebuildPostInjective
import LNF.Reducible.SourceRebuildSemanticNext

public section

/-! Integer active parents come from suspended initialized tuples. Actual scan
exit closes the child while its concrete integer parent remains unfinished. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildPendingParentFrom_integer_member {rows : List RebuildPendingRow} {parent : Int}
    (value : sourceRebuildPendingParentFrom .none rows = .integer parent) :
    ∃ row ∈ rows, row.2.1 = parent := by
  have member : ∀ (items : List RebuildPendingRow) (initial : Value),
      sourceRebuildPendingParentFrom initial items = .integer parent →
      initial = .integer parent ∨ ∃ row ∈ items, row.2.1 = parent := by
    intro items
    induction items with
    | nil => intro initial equal; exact Or.inl equal
    | cons head rest ih =>
      intro initial equal
      rcases ih (.integer head.2.1) equal with same | found
      · exact Or.inr ⟨head,by simp,Value.integer.inj same⟩
      · obtain ⟨row,inRest,same⟩ := found
        exact Or.inr ⟨row,by simp [inRest],same⟩
  rcases member rows .none value with impossible | found
  · cases impossible
  · exact found

theorem sourceRebuildPendingParentChain_activeParentOpen {heap : Heap} {parents intervals : Nat}
    {node parent : Int} {rows : List RebuildPendingRow} {visited : List Value}
    (activeParent : readSubscript heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none rows))
    (parentRead : readSubscript heap (.reference parents) (.integer node) = some (.integer parent))
    (initialized : SourceRebuildInitializedKeyRows rows visited)
    (openRows : SourceRebuildPendingOpenRows heap intervals rows)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1)) :
    SourceRebuildUnfinishedPost heap intervals parent ∧ parent ≠ node := by
  have equal := Option.some.inj (activeParent.symm.trans parentRead)
  obtain ⟨row,member,label⟩ := sourceRebuildPendingParentFrom_integer_member equal
  have unfinished := openRows row member (initialized row member).1
  refine ⟨by simpa only [label] using unfinished,?_⟩
  intro same
  apply activeAbsent
  exact List.mem_map.mpr ⟨row,member,label.trans same⟩

theorem sourceRebuildScan_parentOpenOnExit {before after : OwnedHeap}
    {tree children intervals reverse graph parents stack visited cursor localIndex : Nat}
    {node time finalTime cursorIndex : Int} {receiver : Value}
    {rows : List RebuildPendingRow} {previous : List Value}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (parentField : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (activeParent : readSubscript before.heap (.reference parents) (.integer node) =
      some (sourceRebuildPendingParentFrom .none rows))
    (initialized : SourceRebuildInitializedKeyRows rows previous)
    (openRows : SourceRebuildPendingOpenRows before.heap intervals rows)
    (activeAbsent : node ∉ rows.map (fun row => row.2.1))
    (cursorOwned : before.owners cursor = some (.privateStorage 11))
    (cursorTyped : before.heap cursor = some (.array [receiver,.integer cursorIndex]))
    (shape : SourceIntervalPayloadBelowShape before.heap intervals time)
    (run : SourceRebuildScanRun tree children intervals reverse graph stack visited none node time
      (.reference cursor) localIndex before finalTime after)
    (exited : finalTime ≠ time) :
    ∀ parent, readSubscript after.heap (.reference parents) (.integer node) = some (.integer parent) →
      SourceRebuildUnfinishedPost after.heap intervals parent ∧
      SourceIntervalPostAt after.heap intervals node time ∧ parent ≠ node := by
  induction run generalizing cursorIndex with
  | @skip index before after nextHeap child finalTime next guard tail ih =>
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have currentCursor := sourceRebuildNativeNext_cursorContents cursorTyped next
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
    have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
    dsimp only at parentFrame
    have currentField := (ownedTreeFrame_attribute treeFrame storage.core.fields.owned "pred").trans parentField
    have currentParent : readSubscript nextHeap (.reference parents) (.integer node) =
        some (sourceRebuildPendingParentFrom .none rows) := by
      simpa only [readSubscript,parentFrame] using activeParent
    have currentOpen : SourceRebuildPendingOpenRows nextHeap intervals rows := by
      intro row member ready
      exact (sourceRebuildNext_unfinishedPost_iff storage owned next).mpr (openRows row member ready)
    exact ih current currentField currentParent currentOpen cursorOwned currentCursor
      (sourceRebuildNext_intervalPayloadBelow storage owned shape next) exited
  | child next guard descend => exact False.elim (exited rfl)
  | @exhausted index before after nextHeap next exit =>
    intro parent parentRead
    have owned : none = (none : Option Nat) → ∀ address,
        Value.reference cursor = .reference address → before.owners address = some (.privateStorage 11) := by
      intro _ address equal
      simpa only [← Value.reference.inj equal] using cursorOwned
    obtain ⟨treeFrame,setFrame⟩ := sourceRebuildNext_treeSetFrames owned next
    have current := maintainedHistory_projection storage (sourceRebuildNext_history next)
    have parentOwned := treeFieldRegistry_readOwner (role := .parentDictionary) storage.core.fields (by decide) parentField
    have currentParentOwned : (OwnedHeap.mk nextHeap before.owners).owners parents = some .parentDictionary := parentOwned
    obtain ⟨exitFrame,exitSetFrame⟩ := sourceRebuildExitClock_treeSetFrames current exit
    have parentFrame := (treeFrame parents .parentDictionary parentOwned rfl).1
    have finalFrame := (exitFrame parents .parentDictionary currentParentOwned rfl).1
    have wholeFrame := finalFrame.trans parentFrame
    have oldRead : readSubscript before.heap (.reference parents) (.integer node) = some (.integer parent) := by
      simpa only [readSubscript,wholeFrame] using parentRead
    obtain ⟨unfinished,different⟩ := sourceRebuildPendingParentChain_activeParentOpen
      activeParent oldRead initialized openRows activeAbsent
    have currentUnfinished := (sourceRebuildNext_unfinishedPost_iff storage owned next).mpr unfinished
    have currentShape := sourceRebuildNext_intervalPayloadBelow storage owned shape next
    exact ⟨sourceRebuildExitClock_preservesOtherUnfinishedPost current different exit currentUnfinished,
      (sourceRebuildExitClock_nodePostAt_iff current currentShape exit).mpr rfl,different⟩

end LNF.Reducible.DfsD3
