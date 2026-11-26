module

import LNF.Reducible.SourceUfRebuildDfsStorage
import LNF.Reducible.SourceUfRebuildSweepInputs
public import LNF.Reducible.SourceUfSweepOuter

public section

/-! Interrupted second _rebuild statement: DFS has returned and assigned its
three fields; actual argument evaluation precedes a sweep ending at ValueError.
There is no sweep result tuple, caller UF assignment or counter suffix here.
Saved-input transport through the preceding DFS and the catch remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfFallbackFailureRun (layout : TreeConstructorLayout)
    (self graph pred sources allsources stack visited intervals reverse parents types lp forest : Nat)
    (order : Option Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | failure {dfsAfter after : OwnedHeap}
      (dfs : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before dfsAfter)
      (evaluated : sourceUfSweepArguments dfsAfter.heap self = some
        (.reference pred,.reference layout.tree,.reference intervals,.reference reverse))
      (sweep : SourceUfSweepTraversalRun pred layout.tree intervals reverse parents types lp forest dfsAfter after false) :
      SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest order before after

/-- Every object/owner present when the failing sweep starts is preserved,
including saved payload objects if already present. All four sweep containers
are actually fresh at that boundary; no normal-return rebuild is assumed. -/
theorem sourceUfFallbackFailure_sweepMemory {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest order before after) :
    ∃ dfsAfter, SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before dfsAfter ∧
      SourceOfflinePrivateMemory dfsAfter after ∧ dfsAfter.heap parents = none ∧
      dfsAfter.heap types = none ∧ dfsAfter.heap lp = none ∧ dfsAfter.heap forest = none := by
  cases run with
  | failure dfs evaluated sweep =>
    have storage := sourceUfRebuild_dfsStorage live registry owned dfs
    have memory := sourceUfSweep_traversalMemory storage.1.core.live sweep
    exact ⟨_,dfs,memory⟩

/-- The exception leaves the newly assigned DFS references in place, while
root/succ/pred still equal their BEFORE values. This does not claim rollback. -/
theorem sourceUfFallbackFailure_resultFields {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest order before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference layout.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference reverse) ∧
    readAttribute after.heap (.reference self) "root" = readAttribute before.heap (.reference self) "root" ∧
    readAttribute after.heap (.reference self) "succ" = readAttribute before.heap (.reference self) "succ" ∧
    readAttribute after.heap (.reference self) "pred" = readAttribute before.heap (.reference self) "pred" := by
  cases run with
  | failure dfs evaluated sweep =>
    have storage := sourceUfRebuild_dfsStorage live registry owned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    have fields := sourceUfRebuild_dfsResultFields dfs
    have inputs := sourceUfRebuild_dfsInputFields live registry owned dfs
    obtain ⟨attrs,attrOrder,typed⟩ := ufReadAttribute_beforeType fields.1
    have frame := existingObjects_attribute memory.objects typed
    exact ⟨(frame "dfs_tree").trans fields.1,
      (frame "dfs_int").trans fields.2.1,
      (frame "dfs_revint").trans fields.2.2,
      (frame "root").trans inputs.1,
      (frame "succ").trans inputs.2.1,
      (frame "pred").trans inputs.2.2⟩

end LNF.Reducible.DfsD3
