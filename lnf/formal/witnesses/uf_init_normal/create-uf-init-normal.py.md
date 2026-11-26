from pathlib import Path
f=Path('lnf/formal/LNF/Reducible');old=(f/'SourceUfInitRebuildInputs.lean').read_text()
helpers=old[old.index('private theorem graph_oldOwner'):old.index('theorem sourceUfInitGraphPrefix_dfsObserver')]
s='''import LNF.Reducible.SourceUfRebuildNormal

/-! Actual UF initializer prefix followed by SAME actual normal rebuild.
    Before live/private owner only; no assumed graph or result reads after init. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

'''+helpers+'''inductive SourceUfInitNormalRun (layout : TreeConstructorLayout)
    (self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts : Nat)
    (root : Int) (factor : Value) (order : Option Nat) (before : OwnedHeap) : OwnedHeap → Prop where
  | initialize {initialized after : OwnedHeap}
      (prefixRun : SourceUfInitGraphPrefixRun self graph succCell pred predCell root factor before initialized)
      (rebuild : SourceUfRebuildNormalRun layout self graph pred sources allsources stack visited intervals reverse parents types lp forest tuple counter counts order initialized after) :
      SourceUfInitNormalRun layout self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts root factor order before after

theorem sourceUfInit_normalStorage {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts token : Nat}
    {root : Int} {factor : Value} {order : Option Nat}
    (live : StorageLive before)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfInitNormalRun layout self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts root factor order before after) :
    CallerGraphStorage after layout.tree layout.successors intervals reverse graph pred ∧
      after.owners self = some (.privateStorage token) := by
  cases run with
  | initialize prefixRun rebuild =>
    obtain ⟨initialLive,succMemory,predMemory,succRegistry,predRegistry,rootRead,succRead,predRead,countRead⟩ :=
      sourceUfInitGraphPrefix_rebuildInputs live prefixRun
    exact sourceUfRebuild_normalStorage initialLive succRegistry predRegistry
      (init_oldOwner live owned prefixRun) predRead rebuild

theorem sourceUfInit_normalResultFields {before after : OwnedHeap} {layout : TreeConstructorLayout}
    {self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts token : Nat}
    {root : Int} {factor : Value} {order : Option Nat}
    (live : StorageLive before)
    (owned : before.owners self = some (.privateStorage token))
    (run : SourceUfInitNormalRun layout self graph succCell pred predCell sources allsources stack visited intervals reverse parents types lp forest tuple counter counts root factor order before after) :
    readAttribute after.heap (.reference self) "dfs_tree" = some (.reference layout.tree) ∧
    readAttribute after.heap (.reference self) "dfs_int" = some (.reference intervals) ∧
    readAttribute after.heap (.reference self) "dfs_revint" = some (.reference reverse) ∧
    readAttribute after.heap (.reference self) "lp" = some (.reference lp) ∧
    readAttribute after.heap (.reference self) "loopParent" = some (.reference parents) ∧
    readAttribute after.heap (.reference self) "looptype" = some (.reference types) := by
  cases run with
  | initialize prefixRun rebuild =>
    obtain ⟨initialLive,succMemory,predMemory,succRegistry,predRegistry,rootRead,succRead,predRead,countRead⟩ :=
      sourceUfInitGraphPrefix_rebuildInputs live prefixRun
    exact sourceUfRebuild_normalResultFields initialLive succRegistry predRegistry
      (init_oldOwner live owned prefixRun) predRead rebuild

end LNF.Reducible.DfsD3
'''
(f/'SourceUfInitNormal.lean').write_text(s)
