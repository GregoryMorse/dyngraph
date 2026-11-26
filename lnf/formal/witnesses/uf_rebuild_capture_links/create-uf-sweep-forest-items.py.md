from pathlib import Path
Path('lnf/formal/LNF/Reducible/SourceUfSweepForestItems.lean').write_text('''import LNF.Reducible.SourceUfSweepForestFrame
import LNF.Reducible.SourceUfSweepReturn

/-! Disjointness comes from actual constructor allocation, not an endpoint
    premise. Original item value fields derive live attribute objects after
    the complete traversal, including a rejecting verdict. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfSweep_seedForestTableDistinct {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepSeedDsuPrefixRun pred parents types self forest before after) :
    forest ≠ parents ∧ forest ≠ types := by
  cases run with
  | execute seed call =>
    obtain ⟨_,_,predEntries,keys,parentOrder,typeOrder,_,parentTyped,typeTyped⟩ :=
      sourceUfSweep_parentTypeSeed storage registry seed
    cases call with
    | call keysRead constructor =>
      cases constructor with
      | create allocateSelf dictionary assign items =>
        have fresh := sourceAllocation_originalFresh (allocateOwned_existingObjects allocateSelf) dictionary
        constructor
        · intro same
          rw [same,parentTyped] at fresh
          cases fresh
        · intro same
          rw [same,typeTyped] at fresh
          cases fresh

theorem sourceUfSweep_traversalForestItems {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest : Nat} {accepted : Bool}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepTraversalRun pred tree intervals reverse parents types self forest before after accepted) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      (∀ key item, entries key = some (.reference item) →
        readAttribute after.heap (.reference item) "value" = some (.integer key)) ∧
      (∀ key item, entries key = some (.reference item) →
        ∃ fields fieldOrder, after.heap item = some (.attributes fields fieldOrder)) := by
  cases run with
  | @traverse prefixed after indices accepted prefixRun keys outer =>
    obtain ⟨_,_,_,predEntries,keys,parentOrder,typeOrder,entries,order,
      _,_,_,_,typed,_,valid⟩ := sourceUfSweep_seedDsuPrefix storage registry prefixRun
    have distinct := sourceUfSweep_seedForestTableDistinct storage registry prefixRun
    have values : ∀ key item, entries key = some (.reference item) →
        readAttribute prefixed.heap (.reference item) "value" = some (.integer key) := by
      intro key item entry
      obtain ⟨actual,same,reads⟩ := valid key (.reference item) entry
      cases Value.reference.inj same
      exact reads.1
    exact ⟨entries,order,sourceUfSweep_outerForestFrame typed distinct.1 distinct.2 values outer⟩

theorem sourceUfSweep_returnForestItems {before after : OwnedHeap}
    {tree children intervals reverse graph pred parents types self forest tuple : Nat}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (registry : GraphCellRegistry before pred)
    (run : SourceUfSweepReturnRun pred tree intervals reverse parents types self forest tuple before after) :
    ∃ entries order, after.heap forest = some (.dictionary entries order) ∧
      (∀ key item, entries key = some (.reference item) →
        readAttribute after.heap (.reference item) "value" = some (.integer key)) ∧
      (∀ key item, entries key = some (.reference item) →
        ∃ fields fieldOrder, after.heap item = some (.attributes fields fieldOrder)) := by
  cases run with
  | returned traversal allocate =>
    obtain ⟨entries,order,typed,values,items⟩ := sourceUfSweep_traversalForestItems storage registry traversal
    have frame := allocateOwned_existingObjects allocate
    refine ⟨entries,order,(frame _ _ typed).trans typed,?_,?_⟩
    · intro key item entry
      obtain ⟨fields,fieldOrder,itemTyped⟩ := items key item entry
      exact (existingObjects_attribute frame itemTyped "value").trans (values key item entry)
    · intro key item entry
      obtain ⟨fields,fieldOrder,itemTyped⟩ := items key item entry
      exact ⟨fields,fieldOrder,(frame _ _ itemTyped).trans itemTyped⟩

end LNF.Reducible.DfsD3
''')
