module

public import LNF.Reducible.SourceCallerInsertionRootNil

public section

/-! Parent nil transport for literal deletion operations. Integer parent
    reads exclude the nil virtual target; no child consistency is inferred. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem parentNilContents_set {heap after : Heap} {address : Nat} {root : Int}
    (before : ParentNilContents heap address root) (run : SetMutation heap after) : ParentNilContents after address root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := before
  exact ⟨entries,order,(setMutation_dictionary run typed).trans typed,anchor,onlyRoot⟩

theorem parentNilContents_privateWrite {heap after : Heap} {address frame : Nat} {root : Int} {name : String} {value : Value}
    (before : ParentNilContents heap address root)
    (run : stringKeyWrite heap (.reference frame) name value = some after) : ParentNilContents after address root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := before
  obtain ⟨fields,fieldOrder,frameTyped⟩ := stringKeyWrite_beforeType run
  have different : address ≠ frame := by intro same; rw [same,frameTyped] at typed; cases typed
  refine ⟨entries,order,?_,anchor,onlyRoot⟩
  rw [stringKeyWrite_result frameTyped run]
  exact (replaceObject_other _ _ _ _ different).trans typed

theorem parentNilContents_ownedTreeFrame {before after : OwnedHeap} {address : Nat} {root : Int}
    (nilParents : ParentNilContents before.heap address root)
    (owned : before.owners address = some .parentDictionary)
    (frame : OwnedTreeFrame before after) : ParentNilContents after.heap address root := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := nilParents
  exact ⟨entries,order,(frame address .parentDictionary owned rfl).1.trans typed,anchor,onlyRoot⟩

theorem parentIntegerRead_notNilRoot {heap : Heap} {tree : Value} {node parent root : Int}
    (view : ParentDictionaryView heap tree) (nilParents : ParentNilContents heap view.address root)
    (read : readSubscript heap (.reference view.address) (.integer node) = some (.integer parent)) : node ≠ root := by
  intro same
  subst node
  rw [(parentNilContents_read nilParents).1] at read
  cases read

theorem sourceTreeRemoveEdge_parentNil_ofIntegerRead {heap after : Heap} {tree : Nat} {source target sourceRoot nilRoot parent : Int}
    (view : ParentDictionaryView heap (.reference tree)) (nilParents : ParentNilContents heap view.address nilRoot)
    (read : readSubscript heap (.reference view.address) (.integer target) = some (.integer parent))
    (run : SourceDefaultTreeRemoveEdgeRun heap tree source target sourceRoot after) : ParentNilContents after view.address nilRoot := by
  have realTarget := parentIntegerRead_notNilRoot view nilParents read
  have old := parentNilContents_view view nilParents
  have core : TreeRemoveCoreRun heap (.reference tree) source target sourceRoot after := by
    cases run with
    | returned body depthFalse checkFalse => exact body
  obtain ⟨next,address,effect⟩ := treeRemoveCore_parent source target sourceRoot view core
  refine ⟨next.entries,next.order,by simpa [address] using next.dictionary,?_,?_⟩
  · rw [effect nilRoot]
    simp [Ne.symm realTarget,old.1]
  · intro key nilRead
    rw [effect key] at nilRead
    by_cases virtual : source = sourceRoot
    · apply old.2 key
      simpa [virtual] using nilRead
    · by_cases selected : key = target
      · simp [virtual,selected] at nilRead
      · apply old.2 key
        simpa [virtual,selected] using nilRead

theorem sourceTreeAddEdge_parentNil_anyNilRoot {heap after : Heap} {tree : Nat} {source target sourceRoot nilRoot : Int}
    (view : ParentDictionaryView heap (.reference tree)) (nilParents : ParentNilContents heap view.address nilRoot)
    (run : SourceDefaultTreeAddEdgeRun heap tree source target sourceRoot after) : ParentNilContents after view.address nilRoot := by
  have old := parentNilContents_view view nilParents
  have core : TreeAddCoreRun heap (.reference tree) source target sourceRoot after := by
    cases run with
    | virtualReturn header virtual rootRead append => exact .virtualAppend header virtual rootRead append
    | realReturn different body depthFalse checkFalse => exact body
  have realTarget : target ≠ nilRoot := by
    have fromHeader : ∀ header : TreeAddHeader heap (.reference tree) target sourceRoot, target ≠ nilRoot := by
      intro header
      have field : header.parentDictionary = .reference view.address := Option.some.inj (header.parentRead.symm.trans view.fieldRead)
      have read := header.unparented
      rw [field] at read
      exact parentIntegerRead_notNilRoot view nilParents read
    cases core with
    | virtualAppend actual => exact fromHeader actual
    | real actual => exact fromHeader actual
  obtain ⟨next,address,effect⟩ := treeAddCore_parent source target sourceRoot view core
  refine ⟨next.entries,next.order,by simpa [address] using next.dictionary,?_,?_⟩
  · rw [effect nilRoot]
    simp [Ne.symm realTarget,old.1]
  · intro key read
    rw [effect key] at read
    by_cases selected : key = target
    · simp [selected] at read
    · apply old.2 key
      simpa [selected] using read

theorem sourceDeletionPush_parentNil {before after : OwnedHeap} {parents stack frame : Nat} {root node : Int} {trigger previousRoot : Option Int}
    (nilParents : ParentNilContents before.heap parents root)
    (run : SourceDeletionPushRun stack node trigger previousRoot before frame after) : ParentNilContents after.heap parents root := by
  cases run with
  | push allocate append =>
    exact parentNilContents_array (parentNilContents_existingFrame nilParents (allocateOwned_existingObjects allocate)) (arrayAppend_mutation _ _ _ _ append)

theorem sourceDeletionInitialStack_parentNil {before after : OwnedHeap} {parents stack frame : Nat} {root node : Int} {trigger previousRoot : Option Int}
    (nilParents : ParentNilContents before.heap parents root)
    (run : SourceDeletionInitialStackRun node trigger previousRoot before frame stack after) : ParentNilContents after.heap parents root := by
  cases run with
  | start frame stack =>
    exact parentNilContents_existingFrame (parentNilContents_existingFrame nilParents (allocateOwned_existingObjects frame)) (allocateOwned_existingObjects stack)

theorem parentNilContents_parentView {heap : Heap} {tree address : Nat} {root : Int}
    (nilParents : ParentNilContents heap address root)
    (field : readAttribute heap (.reference tree) "pred" = some (.reference address)) :
    ∃ view : ParentDictionaryView heap (.reference tree), view.address = address := by
  obtain ⟨entries,order,typed,anchor,onlyRoot⟩ := nilParents
  exact ⟨⟨address,entries,order,typed,field⟩,rfl⟩

end LNF.Reducible.DfsD3
