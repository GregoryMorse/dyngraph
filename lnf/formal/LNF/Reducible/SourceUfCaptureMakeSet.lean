module

public import LNF.Reducible.SourceUfMakeSetSavedMemory
import LNF.Reducible.SourceUfForestReceiver

public section

/-! Capture-derived makeSet caller inputs and original native item frames.
    Registration's other graph/DFS/loop writes remain separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceUfInsertionCapture_forestRead {before captured : OwnedHeap} {self : Nat}
    {targets : UfInsertionTargets} {saved : UfInsertionSaved} {links : List UfSavedLink}
    {fields : String → Option Value} {order : List String}
    (typed : before.heap targets.lp = some (.attributes fields order))
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured) :
    sourceOfflineDsuForest captured.heap targets.lp = some targets.forest := by
  have original := sourceUfInsertionCapture_forestField typed capture
  have frame := sourceUfInsertionCapture_existingFrame capture
  have current : readAttribute captured.heap (.reference targets.lp) "djs_forest" =
      some (.reference targets.forest) := by
    simpa only [existingObjects_attribute frame typed "djs_forest"] using original
  simp [sourceOfflineDsuForest, current]

theorem sourceUfCapture_makeSet_savedMemory {before captured after : OwnedHeap}
    {self graph : Nat} {key : Int} {targets : UfInsertionTargets}
    {saved : UfInsertionSaved} {links : List UfSavedLink}
    {fields : String → Option Value} {order : List String}
    (storage : MaintainedBackendStorage before targets.tree targets.children targets.intervals targets.reverse graph)
    (lpTyped : before.heap targets.lp = some (.attributes fields order))
    (forestOwned : before.owners targets.forest = some (.privateStorage 72))
    (capture : SourceUfInsertionCaptureRun self targets saved before links captured)
    (makeSet : SourceUfMakeSetRun targets.lp key captured after) :
    UfInsertionSavedMemory after saved := by
  have history := sourceUfInsertionCapture_history storage capture
  have current := maintainedHistory_projection storage history
  exact sourceUfMakeSetRun_savedMemoryFrame current.core.live
    (sourceUfInsertionCapture_forestRead lpTyped capture)
    (maintainedHistory_oldOwners storage history _ _ forestOwned)
    (sourceUfInsertionCapture_savedMemory storage capture) makeSet

theorem sourceUfMakeSetRun_attributeFrame {before after : OwnedHeap} {self address : Nat} {key : Int}
    {fields : String → Option Value} {order : List String}
    (typed : before.heap address = some (.attributes fields order))
    (run : SourceUfMakeSetRun self key before after) : after.heap address = before.heap address := by
  cases run with
  | present => rfl
  | @insert item forest made written beforeRead absent makeItem forestRead write =>
    have first := sourceOfflineDsuItemRun_existingFrame makeItem _ _ typed
    obtain ⟨entries, keys, forestTyped⟩ := dictionaryWrite_beforeType write
    have separate : address ≠ forest := by
      intro same
      have itemTyped := first.trans typed
      rw [same, forestTyped] at itemTyped
      cases itemTyped
    exact (dictionaryWrite_addressFrame write separate).trans first

end LNF.Reducible.DfsD3
