module

public import LNF.Reducible.SourceDfsInitRegistrationDomains

public section

/-! The five constructor/storage read clauses for the exact literal-init plus
actual default-registration scope. Registered keys include virtual0. Native
graph input is not identified with that domain: full caller embedding, deletion
and restoration histories remain separate acceptance obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

private theorem registration_maintainedHistory {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {vertices final : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (history : SourceDfsRegistrationHistory tree children intervals reverse before vertices after final) :
    MaintainedBackendHistory tree children intervals reverse graph before after := by
  induction history with
  | done => exact .done _
  | add call tail ih =>
    exact maintainedBackendHistory_trans (sourceAddNodeDfs_history storage call)
      (ih (sourceAddNodeDfs_maintained storage call))

theorem sourceInitDfs_registrationOuterReads {heap : Heap} {constructed after : OwnedHeap}
    {layout : TreeConstructorLayout} {graph cell intervals reverse : Nat} {vertices : List Int}
    (reads : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (history : SourceDfsRegistrationHistory layout.tree layout.successors intervals reverse
      constructed [] after vertices) :
    readAttribute after.heap (.reference layout.tree) "succ" = some (.reference layout.successors) ∧
    readAttribute after.heap (.reference layout.tree) "pred" = some (.reference layout.parents) ∧
    (∃ entries order, after.heap layout.parents = some (.dictionary entries order)) ∧
    (∀ key : Int, key = 0 ∨ key ∈ vertices → ∃ address,
      readSubscript after.heap (.reference layout.successors) (.integer key) = some (.reference address)) ∧
    (∀ key : Int, key = 0 ∨ key ∈ vertices → ∃ address,
      readSubscript after.heap (.reference intervals) (.integer key) = some (.reference address)) := by
  have initial := sourceInitDfs_maintained reads seed
  have nativeHistory := registration_maintainedHistory initial history
  have current := maintainedHistory_projection initial nativeHistory
  obtain ⟨order, attributes⟩ := sourceInitDfs_historyAttributes seed nativeHistory
  have parent := (sourceInitDfs_historyDictionaryTypes seed nativeHistory).1
  have domain := sourceInitDfs_registrationRowKeyDomain reads seed history
  refine ⟨?_, ?_, parent, ?_, ?_⟩
  · simp [readAttribute, attributes, constructorAttributes, attributePut]
  · simp [readAttribute, attributes, constructorAttributes, attributePut]
  · intro key member
    have present := (domain key).1.mpr member
    cases lookup : readSubscript after.heap (.reference layout.successors) (.integer key) with
    | none => exact False.elim (present lookup)
    | some value =>
      obtain ⟨address, values, reference, owner, typed⟩ := current.core.children.cells key value lookup
      exact ⟨address, by simpa only [reference] using lookup⟩
  · intro key member
    have present := (domain key).2.mpr member
    cases lookup : readSubscript after.heap (.reference intervals) (.integer key) with
    | none => exact False.elim (present lookup)
    | some value =>
      obtain ⟨clock⟩ := current.core.clock
      obtain ⟨address, reference, owner⟩ := clock.cellsOwned key value lookup
      exact ⟨address, by simpa only [reference] using lookup⟩

end LNF.Reducible.DfsD3
