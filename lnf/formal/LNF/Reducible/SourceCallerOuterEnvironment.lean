module

public import LNF.Reducible.SourceCallerDfsTuple
import LNF.Reducible.SourceDfsOuterMemory
import LNF.Reducible.SourceDfsRebuildRun

public section

/-! The six insertion parameters are populated by the literal caller's
    succ/data[0]/data[1]/data[2]/x/y operands. Deletion also binds pred.
    Tuple/array erasure and native Python calls remain separate physical gaps. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3
universe u

@[expose] def sourceDfsOuterCallEnvironment (heap : Heap) (tuple graph : Nat) (x y : Int) : Option Environment := do
  let (tree,intervals,reverse) ← sourceCallerDfsOperands heap tuple
  pure (bindEnvironment
    (bindEnvironment
      (bindEnvironment
        (bindEnvironment
          (bindEnvironment
            (bindEnvironment (fun _ => none) "succ" (.reference graph))
            "dfs_tree" (.reference tree))
          "dfs_int" (.reference intervals))
        "dfs_revint" (.reference reverse))
      "x" (.integer x))
    "y" (.integer y))

theorem sourceDfsOuterCallEnvironment_bindings {N : Type u} {heap : Heap}
    {layout : SourceLoopLayout N} {source target : N} {tuple : Nat} {env : Environment}
    (operands : sourceCallerDfsOperands heap tuple = some (layout.children.tree,layout.intervals,layout.reverse))
    (run : sourceDfsOuterCallEnvironment heap tuple layout.graph
      (layout.children.label source) (layout.children.label target) = some env) :
    SourceOuterBindings env layout source target := by
  have same : env = bindEnvironment
    (bindEnvironment
      (bindEnvironment
        (bindEnvironment
          (bindEnvironment
            (bindEnvironment (fun _ => none) "succ" (.reference layout.graph))
            "dfs_tree" (.reference layout.children.tree))
          "dfs_int" (.reference layout.intervals))
        "dfs_revint" (.reference layout.reverse))
      "x" (.integer (layout.children.label source)))
    "y" (.integer (layout.children.label target)) := by
    simpa [sourceDfsOuterCallEnvironment,operands] using run.symm
  subst env
  constructor <;> simp [bindEnvironment]

theorem sourceDfsOuterCallEnvironment_deletionBindings {N : Type u} {heap : Heap}
    {layout : SourceLoopLayout N} {source target : N} {tuple predecessor : Nat} {env : Environment}
    (operands : sourceCallerDfsOperands heap tuple = some (layout.children.tree,layout.intervals,layout.reverse))
    (run : sourceDfsOuterCallEnvironment heap tuple layout.graph
      (layout.children.label source) (layout.children.label target) = some env) :
    SourceOuterBindings (bindEnvironment env "pred" (.reference predecessor)) layout source target :=
  outerBindings_afterLocal (sourceDfsOuterCallEnvironment_bindings operands run) "pred" (.reference predecessor) (by decide)

theorem sourceWholeRebuild_returnOperands {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {sources graph allsources stack visited intervals reverse : Nat} {order : Option Nat}
    (run : SourceWholeRebuildRun layout sources graph allsources stack visited intervals reverse order before after) :
    ∃ tuple, after.owners tuple = some (.privateStorage 14) ∧
      sourceCallerDfsOperands after.heap tuple = some (layout.tree,intervals,reverse) := by
  cases run with
  | rebuild setup seed loop returnTuple =>
    obtain ⟨owned,typed⟩ := allocateOwned_new_role returnTuple
    exact ⟨_,owned,by simp [sourceCallerDfsOperands,readSubscript,typed]⟩

end LNF.Reducible.DfsD3
