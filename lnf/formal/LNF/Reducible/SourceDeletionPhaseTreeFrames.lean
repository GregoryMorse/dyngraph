module

public import LNF.Reducible.SourceDeletionFrameNodeLoop

public section

/-! Actual private cursor advances and exit/pop/parent writes frame all owned
    Tree objects. Pending selector nil transport changes parent contents;
    it does not assume an unchanged after hierarchy or selector correctness. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDeletionNext_ownedTreeFrame {before : OwnedHeap} {after : Heap} {intervals reverse : Nat} {cursor : Value} {next : Option Int}
    (owned : ∀ address, cursor = .reference address → before.owners address = some (.privateStorage 21))
    (run : SourceDeletionNextRun intervals reverse cursor before.heap next after) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  cases run with
  | native mode nextRead =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    cases nextRead with
    | nativeYield mode sourceRead indexRead nonnegative valuesRead yieldRead advance =>
      exact ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame (owned address rfl) rfl advance)
    | nativeDone => exact fun _ _ _ _ => ⟨rfl,rfl⟩
    | sortedYield mode yieldRead => cases mode
    | sortedDone mode receiver typed exhausted => cases mode
  | reverseKeys mode source indexRead nonnegative typed scan advance =>
    cases cursor <;> simp [readSubscript] at mode
    rename_i address
    exact ownedTreeFrame_ofHeapFrame (arraySet_foreign_frame (owned address rfl) rfl advance)

theorem sourceDeletionObservedNext_ownedTreeFrame {before : OwnedHeap} {after : Heap} {intervals reverse frame : Nat}
    {frames : List Nat} {cursor : Value} {next : Option Int}
    (memory : DeletionFrameNodeMemory before frames) (member : frame ∈ frames)
    (iterator : stringKeyRead before.heap (.reference frame) "iter" = some cursor)
    (run : SourceDeletionNextRun intervals reverse cursor before.heap next after) : OwnedTreeFrame before ⟨after,before.owners⟩ :=
  sourceDeletionNext_ownedTreeFrame (fun address reference => memory.cursors.iterators frame member address (by simpa [reference] using iterator)) run

theorem sourceDeletionExitClock_ownedTreeFrame {before after : OwnedHeap} {tree children intervals reverse graph ci : Nat} {node time nextTime : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners ci = some privateWindowRole)
    (run : SourceDeletionExitClockRun intervals reverse ci node time before nextTime after) : OwnedTreeFrame before after := by
  cases run with
  | skip => exact fun _ _ _ _ => ⟨rfl,rfl⟩
  | @write timestamped finalHeap guardRead clock lowWrite =>
    obtain ⟨timestamps⟩ := storage.core.clock
    have first := ownedTreeFrame_ofHeapFrame (timestampHeapRun_tree_frame timestamps clock)
    have second := ownedTreeFrame_ofHeapFrame (before := ⟨timestamped,before.owners⟩) (arraySet_foreign_frame (heap := timestamped) owned rfl lowWrite)
    exact nodeClock_ownedTreeFrame_trans first second

theorem privateStackPop_ownedTreeFrame {before : OwnedHeap} {after : Heap} {stack : Nat} {value : Value}
    (owned : before.owners stack = some (.privateStorage 22))
    (run : arrayPopLast before.heap (.reference stack) = some (value,after)) : OwnedTreeFrame before ⟨after,before.owners⟩ := by
  cases typed : before.heap stack <;> simp [arrayPopLast,typed] at run
  rename_i object
  cases object <;> try simp at run
  rename_i values
  cases reversed : values.reverse <;> simp [reversed] at run
  obtain ⟨rfl,rfl⟩ := run
  exact ownedTreeFrame_ofRole rfl (replaceOwned_roleFrame _ owned)

theorem sourceDeletionFinish_ownedTreeFrame {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited stack frame : Nat}
    {rest : List Nat} {node time : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before (frame :: rest))
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) : OwnedTreeFrame before after := by
  cases run with
  | last clock triggerRead rootRead pop empty restEmpty =>
    have first := sourceDeletionExitClock_ownedTreeFrame storage privateMemory.ciOwned clock
    have history := sourceDeletionExitClock_primitives storage clock
    have stackOwner := maintainedHistory_oldOwners storage history _ _ privateMemory.stackOwned
    exact nodeClock_ownedTreeFrame_trans first (privateStackPop_ownedTreeFrame stackOwner pop)
  | @parent clocked popped triggered rooted finalHeap nextTime trigger root parent others length clock triggerRead rootRead pop nonempty positive parentRead restParents storeTrigger storeRoot storeChild =>
    have first := sourceDeletionExitClock_ownedTreeFrame storage privateMemory.ciOwned clock
    have history := sourceDeletionExitClock_primitives storage clock
    have currentStorage := maintainedHistory_projection storage history
    have currentMemory := deletionCursorMemory_primitives storage memory history
    have stackOwner := maintainedHistory_oldOwners storage history _ _ privateMemory.stackOwned
    have second := privateStackPop_ownedTreeFrame stackOwner pop
    have poppedMemory := deletionCursorMemory_primitives currentStorage currentMemory (.array (rebuildArrayPop_mutation pop) (.done _))
    have parentOwner := poppedMemory.owned parent (by simp [restParents])
    have third := privateFrameWrite_ownedTreeFrame (before := ⟨popped,clocked.owners⟩) parentOwner storeTrigger
    have fourth := privateFrameWrite_ownedTreeFrame (before := ⟨triggered,clocked.owners⟩) parentOwner storeRoot
    have fifth := privateFrameWrite_ownedTreeFrame (before := ⟨rooted,clocked.owners⟩) parentOwner storeChild
    exact nodeClock_ownedTreeFrame_trans first (nodeClock_ownedTreeFrame_trans second
      (nodeClock_ownedTreeFrame_trans third (nodeClock_ownedTreeFrame_trans fourth fifth)))

theorem sourceDeletionPending_parentNil {before after : OwnedHeap} {tree children intervals reverse graph pred vc ci frame parents : Nat}
    {source target time nilRoot : Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (owned : before.owners frame = some privateFrameRole)
    (field : readAttribute before.heap (.reference tree) "pred" = some (.reference parents))
    (nilParents : ParentNilContents before.heap parents nilRoot)
    (run : SourceDeletionPendingRun tree children intervals reverse pred vc ci frame source target time before after) : ParentNilContents after.heap parents nilRoot := by
  cases run with
  | none => exact nilParents
  | different read clear triggerRead unequal => exact parentNilContents_privateWrite nilParents clear
  | lastChild read clear triggerRead empty highWrite =>
    exact parentNilContents_array (parentNilContents_privateWrite nilParents clear) (arraySet_mutation highWrite)
  | locate read clear triggerRead nonempty positive rootRead selector storeTrigger storeRoot =>
    have first := parentNilContents_privateWrite nilParents clear
    have frame := privateFrameWrite_ownedTreeFrame owned clear
    have currentField := (ownedTreeFrame_attribute frame storage.core.fields.owned "pred").trans field
    have effect := deletionEffect_privateWrite (tree := tree) (children := children) (intervals := intervals)
      (reverse := reverse) (graph := graph) owned clear
    have second := sourceLocateNextTrigger_parentNil (deletionEffect_storage storage effect) currentField first selector
    exact parentNilContents_privateWrite (parentNilContents_privateWrite second storeTrigger) storeRoot

theorem sourceDeletionObservedNext_parentNil {before : OwnedHeap} {after : Heap} {intervals reverse frame parents : Nat}
    {frames : List Nat} {cursor : Value} {next : Option Int} {nilRoot : Int}
    (memory : DeletionFrameNodeMemory before frames) (member : frame ∈ frames)
    (owned : before.owners parents = some .parentDictionary) (nilParents : ParentNilContents before.heap parents nilRoot)
    (iterator : stringKeyRead before.heap (.reference frame) "iter" = some cursor)
    (run : SourceDeletionNextRun intervals reverse cursor before.heap next after) : ParentNilContents after parents nilRoot :=
  parentNilContents_ownedTreeFrame nilParents owned (sourceDeletionObservedNext_ownedTreeFrame memory member iterator run)

theorem sourceDeletionFinish_parentNil {before after : OwnedHeap} {tree children intervals reverse graph ci vc visited stack frame parents : Nat}
    {rest : List Nat} {node time nilRoot : Int} {result : DeletionStepResult}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (privateMemory : DeletionPrivateMemory before ci vc visited stack) (memory : DeletionCursorMemory before (frame :: rest))
    (owned : before.owners parents = some .parentDictionary) (nilParents : ParentNilContents before.heap parents nilRoot)
    (run : SourceDeletionFinishRun intervals reverse ci stack frame rest node time before result after) : ParentNilContents after.heap parents nilRoot :=
  parentNilContents_ownedTreeFrame nilParents owned (sourceDeletionFinish_ownedTreeFrame storage privateMemory memory run)

end LNF.Reducible.DfsD3
