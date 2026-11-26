module

public import LNF.Reducible.SourceDfsRegistrationDomains
import LNF.Reducible.SourceDfsInitRowKeyDomain

public section

/-! Literal init_dfs followed by actual default registration calls. Native graph
input precedes the initializer; no assumed current storage or row domain.
This scope does not identify the separate UF do_dfs constructor. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceInitDfs_registrationRowKeyDomain {heap : Heap} {constructed after : OwnedHeap}
    {layout : TreeConstructorLayout} {graph cell intervals reverse : Nat} {vertices : List Int}
    (reads : NativeGraphInputReads heap graph)
    (seed : SourceInitDfsRun layout cell intervals reverse (taggedNativeGraph heap graph) constructed)
    (history : SourceDfsRegistrationHistory layout.tree layout.successors intervals reverse
      constructed [] after vertices) :
    ∀ key : Int,
      (readSubscript after.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) := by
  have initial : ∀ key : Int,
      (readSubscript constructed.heap (.reference layout.successors) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ ([] : List Int)) ∧
      (readSubscript constructed.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ ([] : List Int)) := by
    simpa only [List.not_mem_nil, or_false] using sourceInitDfs_rowKeyDomain seed
  exact sourceDfsRegistrationHistory_rowKeyDomain (sourceInitDfs_maintained reads seed) initial history

end LNF.Reducible.DfsD3
