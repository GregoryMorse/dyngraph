from pathlib import Path
f=Path('lnf/formal/LNF/Reducible')
(f/'SourceUfFallbackCounterFrame.lean').write_text('''import LNF.Reducible.SourceUfFallbackAttributeFrame
import LNF.Reducible.SourceUfRejectOriginalCounter

/-! Necessary rejected_ops dependency: actual failing rebuild preserves caller
fields except its three DFS result assignments. No final observer is assumed. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfRebuild_callerNamedFieldFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph sources allsources stack visited intervals reverse token : Nat}
    {mode : Option Nat} {name : String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (owned : before.owners self = some (.privateStorage token))
    (nonTree : name ≠ "dfs_tree") (nonInt : name ≠ "dfs_int") (nonRev : name ≠ "dfs_revint")
    (run : SourceUfRebuildDfsRun layout self graph sources allsources stack visited intervals reverse mode before after) :
    readAttribute after.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
  cases run with
  | @rebuild arguments controls constructed looped returned treeBound intervalBound after root finalTime tuple values treeValue intervalValue reverseValue rootRead rootList graphRead setup seed loop returnTuple unpack treeLocal intervalLocal reverseLocal treeWrite intervalWrite reverseWrite =>
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType rootRead
    have allocationFrame := allocateOwned_old_frame live owned rootList
    have dfs : SourceWholeRebuildRun _ _ _ _ _ _ _ _ _ _ _ := .rebuild setup seed loop returnTuple
    have dfsFrame := sourceWholeRebuild_existingAttributeFrame (allocateOwned_live live rootList)
      (graphRegistry_allocate live registry rootList) (allocationFrame.1.trans typed)
      (allocationFrame.2.trans owned) dfs
    have objectFrame := dfsFrame.1.trans allocationFrame.1
    have first : readAttribute returned.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
      simp only [readAttribute,objectFrame]
    exact (ufAttributeAssign_namedFieldFrame nonRev reverseWrite).trans
      ((ufAttributeAssign_namedFieldFrame nonInt intervalWrite).trans
        ((ufAttributeAssign_namedFieldFrame nonTree treeWrite).trans first))

theorem sourceUfFallbackFailure_callerNamedFieldFrame {before after : OwnedHeap}
    {layout : TreeConstructorLayout}
    {self graph pred sources allsources stack visited intervals reverse parents types lp forest token : Nat}
    {mode : Option Nat} {name : String}
    (live : StorageLive before) (registry : GraphCellRegistry before graph)
    (owned : before.owners self = some (.privateStorage token))
    (nonTree : name ≠ "dfs_tree") (nonInt : name ≠ "dfs_int") (nonRev : name ≠ "dfs_revint")
    (run : SourceUfFallbackFailureRun layout self graph pred sources allsources stack visited intervals reverse
      parents types lp forest mode before after) :
    readAttribute after.heap (.reference self) name = readAttribute before.heap (.reference self) name := by
  cases run with
  | failure dfs evaluated sweep =>
    have first := sourceUfRebuild_callerNamedFieldFrame live registry owned nonTree nonInt nonRev dfs
    have storage := sourceUfRebuild_dfsStorage live registry owned dfs
    have memory := (sourceUfSweep_traversalMemory storage.1.core.live sweep).1
    have fields := sourceUfRebuild_dfsResultFields dfs
    obtain ⟨entries,order,typed⟩ := ufReadAttribute_beforeType fields.1
    exact (existingObjects_attribute memory.objects typed name).trans first

end LNF.Reducible.DfsD3
''')
