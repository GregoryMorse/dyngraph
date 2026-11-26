module

public import LNF.Reducible.SourceRebuildScanPendingDistinct

public section

/-! Executed pop and preparation retain the exact distinct prefix. The active
    label is excluded from that prefix before the native scan resumes. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceRebuildPendingStack_popPrepareDistinct {before after : OwnedHeap} {popped : Heap}
    {stack intervals reverse graph allsources visited : Nat} {node time nextTime : Int}
    {value pre cursor : Value} {rows : List RebuildPendingRow}
    (pending : SourceRebuildPendingStack before stack rows)
    (unique : SourceRebuildPendingDistinct rows)
    (pop : arrayPopLast before.heap (.reference stack) = some (value,popped))
    (nodeRead : readSubscript popped value (.integer 0) = some (.integer node))
    (preRead : readSubscript popped value (.integer 1) = some pre)
    (prepare : SourceRebuildPrepareRun intervals reverse graph allsources visited none node time pre
      ⟨popped,before.owners⟩ cursor nextTime after) :
    ∃ prior tuple, rows = prior ++ [(tuple,node,pre)] ∧ value = .reference tuple ∧
      SourceRebuildPendingStack after stack prior ∧ SourceRebuildPendingDistinct prior ∧
      node ∉ prior.map (fun row => row.2.1) := by
  obtain ⟨prior,tuple,split,equal,poppedPending,_⟩ :=
    sourceRebuildPendingStack_pop pending pop nodeRead preRead
  obtain ⟨prefixUnique,activeAbsent⟩ := sourceRebuildPendingDistinct_pop split unique
  exact ⟨prior,tuple,split,equal,sourceRebuildPendingStack_prepare poppedPending prepare,
    prefixUnique,activeAbsent⟩

end LNF.Reducible.DfsD3
