module

import LNF.Reducible.SourceDfsMaintainedInit
public import LNF.Reducible.SourceDfsBackendMethodHistory

public section

/-! Decode current row references from actual constructor/native history.
    Stores may replace addresses; deletion is represented by absence. Legal
    caller key coverage and embedding into this history remain separate. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

def sourceDfsRowAddress (entries : Int → Option Value) (key : Int) : Option Nat :=
  match entries key with
  | some (.reference address) => some address
  | _ => none

private theorem rowAddress_encoded {entries : Int → Option Value}
    (references : ∀ key value, entries key = some value → ∃ address, value = .reference address)
    (key : Int) : entries key = (sourceDfsRowAddress entries key).map Value.reference := by
  cases read : entries key with
  | none => simp [sourceDfsRowAddress, read]
  | some value =>
    obtain ⟨address, rfl⟩ := references key value read
    simp [sourceDfsRowAddress, read]

theorem sourceDfsLegalHistory_rowRegistry
    {heap : Heap} {constructed after : OwnedHeap} {layout : TreeConstructorLayout}
    {graph cell intervals reverse : Nat}
    (reads : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (history : SourceBackendMethodHistory layout.tree layout.successors intervals reverse graph constructed after) :
    ∃ childRows intervalRows : Int → Option Nat,
      (∀ key, readSubscript after.heap (.reference layout.successors) (.integer key) =
        (childRows key).map Value.reference) ∧
      (∀ key, readSubscript after.heap (.reference intervals) (.integer key) =
        (intervalRows key).map Value.reference) ∧
      (∀ key address, childRows key = some address →
        after.owners address = some (.childList key) ∧ ∃ values, after.heap address = some (.array values)) ∧
      (∀ key address, intervalRows key = some address → after.owners address = some (.intervalList key)) := by
  have storage := sourceBackendMethodHistory_projection (sourceInitDfs_maintained reads seed) history
  obtain ⟨address, entries, order, reference, typed, owned⟩ := storage.core.children.dictionary
  have childTyped : after.heap layout.successors = some (.dictionary entries order) := by
    simpa only [Value.reference.inj reference] using typed
  obtain ⟨clock⟩ := storage.core.clock
  have intervalTyped : after.heap intervals = some (.dictionary clock.intervalEntries clock.intervalOrder) := by
    simpa only [Value.reference.inj clock.intervalReference] using clock.intervalHeap
  have childRefs : ∀ key value, entries key = some value → ∃ address, value = .reference address := by
    intro key value read
    have lookup : readSubscript after.heap (.reference layout.successors) (.integer key) = some value := by
      simpa [readSubscript, childTyped] using read
    obtain ⟨address, values, equal, owner, array⟩ := storage.core.children.cells key value lookup
    exact ⟨address, equal⟩
  have intervalRefs : ∀ key value, clock.intervalEntries key = some value → ∃ address, value = .reference address := by
    intro key value read
    have lookup : readSubscript after.heap (.reference intervals) (.integer key) = some value := by
      simpa [readSubscript, intervalTyped] using read
    obtain ⟨address, equal, owner⟩ := clock.cellsOwned key value lookup
    exact ⟨address, equal⟩
  have childRead : ∀ key, readSubscript after.heap (.reference layout.successors) (.integer key) =
      (sourceDfsRowAddress entries key).map Value.reference := by
    intro key
    simpa [readSubscript, childTyped] using rowAddress_encoded childRefs key
  have intervalRead : ∀ key, readSubscript after.heap (.reference intervals) (.integer key) =
      (sourceDfsRowAddress clock.intervalEntries key).map Value.reference := by
    intro key
    simpa [readSubscript, intervalTyped] using rowAddress_encoded intervalRefs key
  refine ⟨sourceDfsRowAddress entries, sourceDfsRowAddress clock.intervalEntries, childRead, intervalRead, ?_, ?_⟩
  · intro key address read
    have lookup : readSubscript after.heap (.reference layout.successors) (.integer key) = some (.reference address) := by
      rw [childRead, read]; rfl
    obtain ⟨actual, values, equal, owner, array⟩ := storage.core.children.cells key _ lookup
    have same : address = actual := Value.reference.inj equal
    exact ⟨by simpa only [same] using owner, ⟨values, by simpa only [same] using array⟩⟩
  · intro key address read
    have lookup : readSubscript after.heap (.reference intervals) (.integer key) = some (.reference address) := by
      rw [intervalRead, read]; rfl
    obtain ⟨actual, equal, owner⟩ := clock.cellsOwned key _ lookup
    simpa only [Value.reference.inj equal] using owner

end LNF.Reducible.DfsD3
