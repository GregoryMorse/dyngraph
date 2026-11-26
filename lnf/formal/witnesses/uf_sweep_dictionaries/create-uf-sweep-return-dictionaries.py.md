from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfSweepReturnDictionaries.lean').write_text('''import LNF.Reducible.SourceUfSweepDictionaries
import LNF.Reducible.SourceUfSweepReturn

/-! Actual seed/outer/return composition. No payload typing at an intermediate
    or final boundary is supplied as a premise. Contents and DSU correctness
    remain separate from the native dictionary shapes proved here. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfSweep_traversalDictionaries {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest : Nat} {accepted : Bool}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepTraversalRun pred tree intervals reverse parents types self forest before after accepted) :
    (∃ entries order, after.heap parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap types = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap forest = some (.dictionary entries order)) := by
  cases run with
  | traverse prefixRun keys outer =>
    obtain ⟨_,_,_,predEntries,keys,parentOrder,typeOrder,entries,order,
      _,_,parentTyped,typeTyped,forestTyped,_,_⟩ :=
      sourceUfSweep_seedDsuPrefix storage registry prefixRun
    exact ⟨sourceUfSweep_outerDictionary parentTyped outer,
      sourceUfSweep_outerDictionary typeTyped outer,
      sourceUfSweep_outerDictionary forestTyped outer⟩

theorem sourceUfSweep_returnDictionaries {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest tuple : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepReturnRun pred tree intervals reverse parents types self forest tuple before after) :
    (∃ entries order, after.heap parents = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap types = some (.dictionary entries order)) ∧
    (∃ entries order, after.heap forest = some (.dictionary entries order)) ∧
    after.heap tuple = some (.array [.reference self,.reference parents,.reference types]) := by
  cases run with
  | returned traversal allocate =>
    obtain ⟨⟨pe,po,parentTyped⟩,⟨te,to,typeTyped⟩,⟨fe,fo,forestTyped⟩⟩ :=
      sourceUfSweep_traversalDictionaries storage registry traversal
    have frame := allocateOwned_existingObjects allocate
    exact ⟨⟨pe,po,(frame _ _ parentTyped).trans parentTyped⟩,
      ⟨te,to,(frame _ _ typeTyped).trans typeTyped⟩,
      ⟨fe,fo,(frame _ _ forestTyped).trans forestTyped⟩,(allocateOwned_new_role allocate).2⟩

end LNF.Reducible.DfsD3
''')
