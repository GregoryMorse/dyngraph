module

public import LNF.Reducible.SourceUfRejectBoundObservations
import LNF.Reducible.SourceCallerConstructorAttributes

public section

/-! Literal UFHybridLNF.__init__ prefix, ending BEFORE _rebuild().
    Necessary origin of the caller graph receivers; no full constructor/history
    result or rebuild frame is assumed. Existing native allocations are reused. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

inductive SourceUfInitGraphPrefixRun (self successors succCell predecessors predCell : Nat)
    (root : Int) (factor : Value) (before : OwnedHeap) : OwnedHeap → Prop where
  | initializeRun {rooted factored successored succBound predecessored predBound
      rebuildsBound fastBound fallbackBound after : OwnedHeap}
      (rootWrite : ownedTreeAttributeAssign before self "root" (.integer root) = some rooted)
      (factorWrite : ownedTreeAttributeAssign rooted self "rebuild_factor" factor = some factored)
      (succAllocate : SourceCallerRootGraphRun root successors succCell factored successored)
      (succWrite : ownedTreeAttributeAssign successored self "succ" (.reference successors) = some succBound)
      (predAllocate : SourceCallerRootGraphRun root predecessors predCell succBound predecessored)
      (predWrite : ownedTreeAttributeAssign predecessored self "pred" (.reference predecessors) = some predBound)
      (rebuildsWrite : ownedTreeAttributeAssign predBound self "rebuilds" (.integer 0) = some rebuildsBound)
      (fastWrite : ownedTreeAttributeAssign rebuildsBound self "fast_path_ops" (.integer 0) = some fastBound)
      (fallbackWrite : ownedTreeAttributeAssign fastBound self "fallback_ops" (.integer 0) = some fallbackBound)
      (rejectedWrite : ownedTreeAttributeAssign fallbackBound self "rejected_ops" (.integer 0) = some after) :
      SourceUfInitGraphPrefixRun self successors succCell predecessors predCell root factor before after

theorem sourceUfInitGraphPrefix_graphReceiverReads {before after : OwnedHeap}
    {self successors succCell predecessors predCell : Nat} {root : Int} {factor : Value}
    (run : SourceUfInitGraphPrefixRun self successors succCell predecessors predCell root factor before after) :
    readAttribute after.heap (.reference self) "succ" = some (.reference successors) ∧
    readAttribute after.heap (.reference self) "pred" = some (.reference predecessors) ∧
    readAttribute after.heap (.reference self) "rejected_ops" = some (.integer 0) := by
  cases run with
  | @initializeRun rooted factored successored succBound predecessored predBound rebuildsBound fastBound fallbackBound after rootWrite factorWrite succAllocate succWrite predAllocate predWrite rebuildsWrite fastWrite fallbackWrite rejectedWrite =>
    have succField : readAttribute succBound.heap (.reference self) "succ" = some (.reference successors) := by
      rw [ufAttributeAssign_read succWrite "succ"]
      rfl
    obtain ⟨attrs,order,typed⟩ := ufReadAttribute_beforeType succField
    have predFrame := sourceCallerRootGraphRun_attributeFrame typed predAllocate
    have succBeforePred : readAttribute predecessored.heap (.reference self) "succ" = some (.reference successors) := by
      simpa only [readAttribute,predFrame] using succField
    have succAfterPred := (ufAttributeAssign_namedFieldFrame (by decide : "succ" ≠ "pred") predWrite).trans succBeforePred
    have predAfterPred : readAttribute predBound.heap (.reference self) "pred" = some (.reference predecessors) := by
      rw [ufAttributeAssign_read predWrite "pred"]
      rfl
    have retain : ∀ name, name ≠ "rebuilds" → name ≠ "fast_path_ops" → name ≠ "fallback_ops" → name ≠ "rejected_ops" →
        readAttribute after.heap (.reference self) name = readAttribute predBound.heap (.reference self) name := by
      intro name nonRebuild nonFast nonFallback nonRejected
      exact (ufAttributeAssign_namedFieldFrame nonRejected rejectedWrite).trans
        ((ufAttributeAssign_namedFieldFrame nonFallback fallbackWrite).trans
          ((ufAttributeAssign_namedFieldFrame nonFast fastWrite).trans
            (ufAttributeAssign_namedFieldFrame nonRebuild rebuildsWrite)))
    refine ⟨(retain "succ" (by decide) (by decide) (by decide) (by decide)).trans succAfterPred,
      (retain "pred" (by decide) (by decide) (by decide) (by decide)).trans predAfterPred,?_⟩
    rw [ufAttributeAssign_read rejectedWrite "rejected_ops"]
    rfl

end LNF.Reducible.DfsD3
