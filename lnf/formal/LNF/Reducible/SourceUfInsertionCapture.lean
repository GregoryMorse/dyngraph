module

public import LNF.Reducible.SourceUfOperationsRestore

public section

/-! Literal prepared _snapshot_uf_insertion evaluation before registration.
    Old targets are native BEFORE reads; no returned snapshot correctness or
    AFTER memory premise. Whole rejection/caller and physical claims remain open. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

structure UfInsertionTargets where
  tree : Nat
  intervals : Nat
  reverse : Nat
  children : Nat
  lp : Nat
  forest : Nat
  parents : Nat
  types : Nat
  counts : Nat
  work : Int
  lastSize : Int

structure UfInsertionSaved where
  dfs : DfsRestoreInputs
  dfsTuple : Nat
  childRows : Nat
  intervalRows : Nat
  forestValues : Nat
  linksList : Nat
  parentValues : Nat
  typeValues : Nat
  countValues : Nat
  tuple : Nat

@[expose] def ufInsertionTupleValues (targets : UfInsertionTargets) (saved : UfInsertionSaved) : List Value :=
  [.reference targets.tree, .reference targets.intervals, .reference targets.reverse,
   .reference saved.dfsTuple, .reference saved.childRows, .reference saved.intervalRows,
   .reference targets.lp, .reference saved.forestValues, .reference saved.linksList,
   .reference targets.parents, .reference saved.parentValues, .reference targets.types,
   .reference saved.typeValues, .reference targets.counts, .reference saved.countValues,
   .integer targets.work, .integer targets.lastSize]

def UfInsertionTargetReads (heap : Heap) (self : Nat) (targets : UfInsertionTargets) : Prop :=
  readAttribute heap (.reference self) "dfs_tree" = some (.reference targets.tree) ∧
  readAttribute heap (.reference self) "dfs_int" = some (.reference targets.intervals) ∧
  readAttribute heap (.reference self) "dfs_revint" = some (.reference targets.reverse) ∧
  readAttribute heap (.reference targets.tree) "succ" = some (.reference targets.children) ∧
  readAttribute heap (.reference self) "lp" = some (.reference targets.lp) ∧
  sourceOfflineDsuForest heap targets.lp = some targets.forest ∧
  readAttribute heap (.reference self) "loopParent" = some (.reference targets.parents) ∧
  readAttribute heap (.reference self) "looptype" = some (.reference targets.types) ∧
  readAttribute heap (.reference self) "loopcounts" = some (.reference targets.counts) ∧
  readAttribute heap (.reference self) "work" = some (.integer targets.work) ∧
  readAttribute heap (.reference self) "last_size" = some (.integer targets.lastSize)

inductive SourceUfInsertionCaptureRun (self : Nat) (targets : UfInsertionTargets)
    (saved : UfInsertionSaved) (before : OwnedHeap) : List UfSavedLink → OwnedHeap → Prop where
  | capture {d c i f l p t n after : OwnedHeap} {links : List UfSavedLink}
      (treeRead : readAttribute before.heap (.reference self) "dfs_tree" = some (.reference targets.tree))
      (intRead : readAttribute before.heap (.reference self) "dfs_int" = some (.reference targets.intervals))
      (revRead : readAttribute before.heap (.reference self) "dfs_revint" = some (.reference targets.reverse))
      (dfs : SourceDfsSnapshotRun targets.tree targets.children targets.intervals targets.reverse before saved.dfs saved.dfsTuple d)
      (childRead : readAttribute d.heap (.reference targets.tree) "succ" = some (.reference targets.children))
      (childCopy : SourceSnapshotShallowDictionaryRun targets.children saved.childRows d c)
      (intCopy : SourceSnapshotShallowDictionaryRun targets.intervals saved.intervalRows c i)
      (lpRead : readAttribute i.heap (.reference self) "lp" = some (.reference targets.lp))
      (forestRead : sourceOfflineDsuForest i.heap targets.lp = some targets.forest)
      (forestCopy : SourceSnapshotShallowDictionaryRun targets.forest saved.forestValues i f)
      (lpAgain : readAttribute f.heap (.reference self) "lp" = some (.reference targets.lp))
      (forestAgain : sourceOfflineDsuForest f.heap targets.lp = some targets.forest)
      (linkCopy : SourceUfLinksCaptureRun targets.forest saved.linksList f links l)
      (parentsRead : readAttribute l.heap (.reference self) "loopParent" = some (.reference targets.parents))
      (parentsCopy : SourceSnapshotShallowDictionaryRun targets.parents saved.parentValues l p)
      (typesRead : readAttribute p.heap (.reference self) "looptype" = some (.reference targets.types))
      (typesCopy : SourceSnapshotShallowDictionaryRun targets.types saved.typeValues p t)
      (countsRead : readAttribute t.heap (.reference self) "loopcounts" = some (.reference targets.counts))
      (countsCopy : SourceSnapshotListRun targets.counts saved.countValues t n)
      (workRead : readAttribute n.heap (.reference self) "work" = some (.integer targets.work))
      (sizeRead : readAttribute n.heap (.reference self) "last_size" = some (.integer targets.lastSize))
      (returnTuple : allocateOwned n saved.tuple (.privateStorage 92) (.array (ufInsertionTupleValues targets saved)) = some after) :
      SourceUfInsertionCaptureRun self targets saved before links after

theorem sourceUfInsertionCapture_existingFrame {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (run : SourceUfInsertionCaptureRun self targets saved before links after) : ExistingObjectFrame before.heap after.heap := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    exact existingObjects_trans (sourceDfsSnapshot_existingFrame dfs)
      (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame childCopy)
        (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame intCopy)
          (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame forestCopy)
            (existingObjects_trans (sourceUfLinksCapture_existingFrame linkCopy)
              (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame parentsCopy)
                (existingObjects_trans (sourceSnapshotShallowDictionary_existingFrame typesCopy)
                  (existingObjects_trans (sourceSnapshotList_existingFrame countsCopy) (allocateOwned_existingObjects returnTuple))))))))

theorem sourceUfInsertionCapture_tuple {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    after.heap saved.tuple = some (.array (ufInsertionTupleValues targets saved)) := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    exact (allocateOwned_new_role returnTuple).2

theorem sourceUfInsertionCapture_oldTargets {before after : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {selfObject treeObject lpObject : Object}
    (selfTyped : before.heap self = some selfObject)
    (treeTyped : before.heap targets.tree = some treeObject)
    (lpTyped : before.heap targets.lp = some lpObject)
    (run : SourceUfInsertionCaptureRun self targets saved before links after) :
    UfInsertionTargetReads before.heap self targets := by
  cases run with
  | capture treeRead intRead revRead dfs childRead childCopy intCopy lpRead forestRead forestCopy lpAgain forestAgain linkCopy parentsRead parentsCopy typesRead typesCopy countsRead countsCopy workRead sizeRead returnTuple =>
    have hd := sourceDfsSnapshot_existingFrame dfs
    have hc := existingObjects_trans hd (sourceSnapshotShallowDictionary_existingFrame childCopy)
    have hi := existingObjects_trans hc (sourceSnapshotShallowDictionary_existingFrame intCopy)
    have hf := existingObjects_trans hi (sourceSnapshotShallowDictionary_existingFrame forestCopy)
    have hl := existingObjects_trans hf (sourceUfLinksCapture_existingFrame linkCopy)
    have hp := existingObjects_trans hl (sourceSnapshotShallowDictionary_existingFrame parentsCopy)
    have ht := existingObjects_trans hp (sourceSnapshotShallowDictionary_existingFrame typesCopy)
    have hn := existingObjects_trans ht (sourceSnapshotList_existingFrame countsCopy)
    have oldForest : sourceOfflineDsuForest before.heap targets.lp = some targets.forest := by
      simpa only [sourceOfflineDsuForest, existingObjects_attribute hi lpTyped "djs_forest"] using forestRead
    exact ⟨treeRead,intRead,revRead,
      (existingObjects_attribute hd treeTyped "succ").symm.trans childRead,
      (existingObjects_attribute hi selfTyped "lp").symm.trans lpRead,oldForest,
      (existingObjects_attribute hl selfTyped "loopParent").symm.trans parentsRead,
      (existingObjects_attribute hp selfTyped "looptype").symm.trans typesRead,
      (existingObjects_attribute ht selfTyped "loopcounts").symm.trans countsRead,
      (existingObjects_attribute hn selfTyped "work").symm.trans workRead,
      (existingObjects_attribute hn selfTyped "last_size").symm.trans sizeRead⟩

end LNF.Reducible.DfsD3
