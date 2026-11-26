module

public import LNF.Reducible.SourceDfsOldRowKeys
import LNF.Reducible.SourceDfsRegisteredRowKeys

public section

/-! Exact row domains through finite sequences of actual default registration
calls. The initial domain/storage is explicit; caller initialization, graph
synchronization, deletion and restore are separate obligations. -/
set_option autoImplicit false
namespace LNF.Reducible.DfsD3

theorem sourceAddNodeDfs_rowKeyDomain {before after : OwnedHeap}
    {tree children intervals reverse graph childCell intervalCell : Nat}
    {node : Int} {vertices : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : ∀ key : Int,
      (readSubscript before.heap (.reference children) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) ∧
      (readSubscript before.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices))
    (run : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before after) :
    ∀ key : Int,
      (readSubscript after.heap (.reference children) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ node :: vertices) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ node :: vertices) := by
  intro key
  by_cases same : key = node
  · subst key
    obtain ⟨child, interval⟩ := sourceAddNodeDfs_rowKeys storage run
    simp [child, interval]
  · obtain ⟨child, interval⟩ := sourceAddNodeDfs_oldRowKeys storage same run
    simpa only [child, interval, List.mem_cons, same, false_or] using domain key

/-- Chronological source calls, with the registered vertex list accumulated in
execution order. No abstract AFTER domain or primitive heap update is admitted. -/
inductive SourceDfsRegistrationHistory (tree children intervals reverse : Nat) :
    OwnedHeap → List Int → OwnedHeap → List Int → Prop where
  | done (state : OwnedHeap) (vertices : List Int) :
      SourceDfsRegistrationHistory tree children intervals reverse state vertices state vertices
  | add {before middle after : OwnedHeap} {vertices final : List Int}
      {node : Int} {childCell intervalCell : Nat}
      (call : SourceAddNodeDfsRun tree children intervals reverse node childCell intervalCell before middle)
      (tail : SourceDfsRegistrationHistory tree children intervals reverse middle (node :: vertices) after final) :
      SourceDfsRegistrationHistory tree children intervals reverse before vertices after final

theorem sourceDfsRegistrationHistory_rowKeyDomain {before after : OwnedHeap}
    {tree children intervals reverse graph : Nat} {vertices final : List Int}
    (storage : MaintainedBackendStorage before tree children intervals reverse graph)
    (domain : ∀ key : Int,
      (readSubscript before.heap (.reference children) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices) ∧
      (readSubscript before.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ vertices))
    (history : SourceDfsRegistrationHistory tree children intervals reverse before vertices after final) :
    ∀ key : Int,
      (readSubscript after.heap (.reference children) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ final) ∧
      (readSubscript after.heap (.reference intervals) (.integer key) ≠ none ↔ key = 0 ∨ key ∈ final) := by
  induction history with
  | done => exact domain
  | add call tail ih =>
    exact ih (sourceAddNodeDfs_maintained storage call)
      (sourceAddNodeDfs_rowKeyDomain storage domain call)

end LNF.Reducible.DfsD3
