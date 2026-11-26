module

public import LNF.Reducible.SourceUfRebuildCounters

public section

/-! Chronological normal UF rebuild: actual DFS, sweep/unpack/receiver writes,
    then native counter suffix. Exception and library realization remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfRebuildNormalRun (layout : TreeConstructorLayout)
    (self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts : Nat)
    (order : Option Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | rebuild {dfsAfter sweepAfter after : OwnedHeap}
      (dfsRun : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse order before dfsAfter)
      (sweepRun : SourceUfRebuildSweepRun self pred layout.tree intervals reverse parents types lp forest tuple dfsAfter sweepAfter)
      (suffix : SourceUfRebuildCounterSuffixRun self counter counts sweepAfter after) :
      SourceUfRebuildNormalRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts order before after

private theorem sweepFieldFrame {before after : OwnedHeap}
    {self pred tree intervals reverse parents types lp forest tuple : Nat}
    {attrs : String → Option Value} {attrOrder : List String} {name : String}
    (live : StorageLive before) (typed : before.heap self = some (.attributes attrs attrOrder))
    (nonLp : name ≠ "lp") (nonParents : name ≠ "loopParent") (nonTypes : name ≠ "looptype")
    (run : SourceUfRebuildSweepRun self pred tree intervals reverse parents types lp forest tuple before after) :
    readAttribute after.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
  cases run with
  | rebuild evaluated sweep unpack lpLocal parentLocal typeLocal lpWrite parentWrite typeWrite =>
    have memory := (sourceUfSweep_returnMemory live sweep).1
    exact (ufAttributeAssign_namedFieldFrame nonTypes typeWrite).trans
      ((ufAttributeAssign_namedFieldFrame nonParents parentWrite).trans
        ((ufAttributeAssign_namedFieldFrame nonLp lpWrite).trans
          (existingObjects_attribute memory.objects typed name)))

theorem sourceUfRebuild_normalStorage {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts token : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (predRegistry : GraphCellRegistry before pred)
    (owned : before.owners self = some (.privateStorage token))
    (predRead : readAttribute before.heap (.reference self) "pred" = some (.reference pred))
    (run : SourceUfRebuildNormalRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts order before after) :
    CallerGraphStorage after layout.tree layout.successors intervals reverse graph pred ∧
      after.owners self = some (.privateStorage token) := by
  cases run with
  | rebuild dfsRun sweepRun suffix =>
    have first := sourceUfRebuild_dfsSweepStorage live registry predRegistry owned predRead dfsRun sweepRun
    exact sourceUfRebuild_counterSuffixStorage first.1 first.2.1 suffix

theorem sourceUfRebuild_normalResultFields {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts token : Nat}
    {order : Option Nat}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (predRegistry : GraphCellRegistry before pred)
    (owned : before.owners self = some (.privateStorage token))
    (predRead : readAttribute before.heap (.reference self) "pred" = some (.reference pred))
    (run : SourceUfRebuildNormalRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts order before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference layout.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference reverse) ∧
    readAttribute after.heap (.reference self) "lp" = some (.reference lp) ∧
    readAttribute after.heap (.reference self) "loopParent" = some (.reference parents) ∧
    readAttribute after.heap (.reference self) "looptype" = some (.reference types) := by
  cases run with
  | rebuild dfsRun sweepRun suffix =>
    have inputs := sourceUfRebuild_sweepInputs live registry predRegistry owned predRead dfsRun
    have sweepStorage := sourceUfRebuild_sweepStorage
      ⟨inputs.1.core,inputs.1.graph,inputs.2.1⟩ inputs.2.2.1 sweepRun
    have dfsFields := sourceUfRebuild_dfsResultFields dfsRun
    obtain ⟨attrs,attrOrder,typed⟩ := ufReadAttribute_beforeType dfsFields.1
    have sweepFrame : ∀ name, name ≠ "lp" → name ≠ "loopParent" → name ≠ "looptype" →
        readAttribute _ (.reference self) name = readAttribute _ (.reference self) name :=
      fun name a b c => sweepFieldFrame inputs.1.core.live typed a b c sweepRun
    have suffixFrame : ∀ name, name ≠ "loopcounts" → name ≠ "work" → name ≠ "last_size" → name ≠ "rebuilds" →
        readAttribute after.heap (.reference self) name = readAttribute _ (.reference self) name :=
      fun name a b c d => sourceUfRebuild_counterSuffixFieldFrame sweepStorage.1.core.live a b c d suffix
    have loopFields := sourceUfRebuild_sweepResultFields sweepRun
    exact ⟨(suffixFrame "dfs_tree" (by decide) (by decide) (by decide) (by decide)).trans
        ((sweepFrame "dfs_tree" (by decide) (by decide) (by decide)).trans dfsFields.1),
      (suffixFrame "dfs_int" (by decide) (by decide) (by decide) (by decide)).trans
        ((sweepFrame "dfs_int" (by decide) (by decide) (by decide)).trans dfsFields.2.1),
      (suffixFrame "dfs_revint" (by decide) (by decide) (by decide) (by decide)).trans
        ((sweepFrame "dfs_revint" (by decide) (by decide) (by decide)).trans dfsFields.2.2),
      (suffixFrame "lp" (by decide) (by decide) (by decide) (by decide)).trans loopFields.1,
      (suffixFrame "loopParent" (by decide) (by decide) (by decide) (by decide)).trans loopFields.2.1,
      (suffixFrame "looptype" (by decide) (by decide) (by decide) (by decide)).trans loopFields.2.2⟩

end LNF.Reducible.DfsD3
