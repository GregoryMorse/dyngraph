module

public import LNF.Reducible.SourceCallerNodeParentNil

public section

/-! Actual root1 caller construction derives the virtual-root nil anchor and
    no-other-nil property through interleaved constructors. No current nil map. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceCallerInitDfsTupleRun_parentNil {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat}
    (run : SourceCallerInitDfsTupleRun layout cell intervals reverse tuple before after) : ParentNilContents after.heap layout.parents 0 := by
  cases run with
  | initializeRun init allocate => exact parentNilContents_existingFrame (sourceInitDfs_parentNil init) (allocateOwned_existingObjects allocate)

theorem sourceCallerInitDfsRootRun_parentNil {before after : OwnedHeap} {layout : TreeConstructorLayout} {cell intervals reverse tuple : Nat} {root : Int}
    (live : StorageLive before) (different : root ≠ 0)
    (run : SourceCallerInitDfsRootRun layout cell intervals reverse tuple root before after) : ParentNilContents after.heap layout.parents 0 := by
  cases run with
  | root init operands addRoot =>
    have core := (sourceCallerInitDfsTupleRun_result live init).1
    have nilParents := sourceCallerInitDfsTupleRun_parentNil init
    obtain ⟨order,typed⟩ := sourceCallerInitDfsTupleRun_attributes init
    have fields := sourceCallerDefaultFields_ofAttributes typed
    exact sourceCallerAddNodeDfs_parentNil core fields.1 fields.2.2.1 nilParents different addRoot

theorem sourceCallerRootGraphRun_parentNil {before after : OwnedHeap} {parents dictionary cell : Nat} {root virtualRoot : Int}
    (nilParents : ParentNilContents before.heap parents virtualRoot)
    (run : SourceCallerRootGraphRun root dictionary cell before after) : ParentNilContents after.heap parents virtualRoot := by
  cases run with
  | construct set allocate =>
    exact parentNilContents_existingFrame
      (parentNilContents_existingFrame nilParents (allocateOwned_existingObjects set)) (allocateOwned_existingObjects allocate)

theorem sourceRedSeqStateRun_parentNil {before after : OwnedHeap} {layout : SourceRedSeqStateLayout} {root : Int}
    (live : StorageLive before) (different : root ≠ 0) (run : SourceRedSeqStateRun layout root before after) :
    ParentNilContents after.heap layout.dfs.parents 0 := by
  cases run with
  | initializeRun dfs lnf successors predecessors returnTuple =>
    have first := sourceCallerInitDfsRootRun_parentNil live different dfs
    have core := (sourceCallerInitDfsRootRun_result live dfs).1
    have second := parentNilContents_existingFrame first (sourceLnfInitRootRun_privateMemory core.live lnf).objects
    exact parentNilContents_existingFrame
      (sourceCallerRootGraphRun_parentNil (sourceCallerRootGraphRun_parentNil second successors) predecessors)
      (allocateOwned_existingObjects returnTuple)

theorem sourceRedSeqStateRun_root1ParentReads {before after : OwnedHeap} {layout : SourceRedSeqStateLayout}
    (live : StorageLive before) (run : SourceRedSeqStateRun layout 1 before after) :
    readSubscript after.heap (.reference layout.dfs.parents) (.integer 0) = some .none ∧
    ∀ key, readSubscript after.heap (.reference layout.dfs.parents) (.integer key) = some .none → key = 0 :=
  parentNilContents_read (sourceRedSeqStateRun_parentNil live (by decide) run)

end LNF.Reducible.DfsD3
