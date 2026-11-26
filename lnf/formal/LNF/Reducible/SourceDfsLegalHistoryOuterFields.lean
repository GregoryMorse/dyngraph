module

public import LNF.Reducible.SourceDfsMaintainedHistory
import LNF.Reducible.SourceDfsConstructorTypes

public section

/-! Constructor-derived current field reads through the existing joint
    mutation/copy history followed by maintained primitive history. This is a
    finite representation clause, not a claim that every caller execution has
    already been embedded into these histories. No current-read certificate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceDfsLegalHistory_outerFieldReads
    {before constructed middle after : OwnedHeap} {layout : TreeConstructorLayout}
    {root : Int} {check depth : Bool} {intervals reverse graph : Nat}
    (seed : SourceBackendSeedRun layout root check depth intervals reverse before constructed)
    (joint : JointBackendHistory layout.tree layout.successors intervals reverse constructed middle)
    (history : MaintainedBackendHistory layout.tree layout.successors intervals reverse graph middle after) :
    readAttribute after.heap (.reference layout.tree) "succ" = some (.reference layout.successors) ∧
    readAttribute after.heap (.reference layout.tree) "pred" = some (.reference layout.parents) ∧
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) := by
  obtain ⟨order, typed⟩ := sourceBackendHistory_attributes seed joint
  have frame := maintainedHistory_attributeFrame typed history
  have child := sourceBackendHistory_attributeRead seed joint "succ"
  have parent := sourceBackendHistory_attributeRead seed joint "pred"
  have parentTyped := (sourceBackendHistory_dictionaryTypes seed joint).1
  refine ⟨?_, ?_, maintainedHistory_dictionaryType parentTyped history⟩
  · simpa only [readAttribute, frame] using
      (show readAttribute middle.heap (.reference layout.tree) "succ" =
        some (.reference layout.successors) from by
          cases depth <;> simpa [constructorAttributes, attributePut] using child)
  · simpa only [readAttribute, frame] using
      (show readAttribute middle.heap (.reference layout.tree) "pred" =
        some (.reference layout.parents) from by
          cases depth <;> simpa [constructorAttributes, attributePut] using parent)

end LNF.Reducible.DfsD3
