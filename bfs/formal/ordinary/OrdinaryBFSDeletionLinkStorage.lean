module
public import OrdinaryBFSVirtualTreeStorage
public import OrdinaryBFSDeletionCleanupRun

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. Apply sparse link support to the
actual reverse-log cleanup that removes the last dead vertices. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSState OrdinaryBFSDeletionRepairState
open OrdinaryBFSDeletionCleanupRun OrdinaryBFSDeletionDispatch
variable {α : Type} [DecidableEq α]

theorem erase_supported (r : α) (s : Body α) (v : α) (valid : VirtualTree.Model r s.tree)
    (away : v ≠ r) (before : TreeSupport r s.tree) : TreeSupport r (erase r s v).tree := by
  have preparation := (VirtualPrepare.correct_cost r s.tree v valid away).1
  exact remove_node_supported r _ v preparation.valid (prepare_supported r s.tree v valid away before)
    preparation.raw

theorem cleanup_supported (r : α) (old : State α) (done log : List α) (s : Body α)
    (h : Residue r old done (log.filter s.unreachable) s) (root : r ∈ done)
    (keep : ∀ v ∈ done, s.unreachable v = false)
    (order : log.Pairwise (fun u v => old.level v ≤ old.level u)) (unique : log.Nodup)
    (before : TreeSupport r s.tree) : TreeSupport r (cleanup r log s).tree := by
  induction log generalizing s with
  | nil => exact before
  | cons v rest ih =>
    have levels := List.pairwise_cons.mp order
    have tail := List.nodup_cons.mp unique
    cases flag : s.unreachable v with
    | false =>
      have state : Residue r old done (rest.filter s.unreachable) s := by simpa [flag] using h
      simpa only [cleanup,flag,Bool.false_eq_true,ite_false] using ih s state keep levels.2 tail.2 before
    | true =>
      have state : Residue r old done (v :: rest.filter s.unreachable) s := by simpa [flag] using h
      have gone : v ∉ done := by
        intro inside
        have contradiction := keep v inside
        rw [flag] at contradiction
        cases contradiction
      have deadUnique : (v :: rest.filter s.unreachable).Nodup :=
        List.nodup_cons.mpr ⟨fun inside => tail.1 (List.mem_filter.mp inside).1,tail.2.filter _⟩
      have current := (erase_preserves r v old done (rest.filter s.unreachable) s state root gone
        (fun w inside => levels.1 w (List.mem_filter.mp inside).1) deadUnique).1
      have supported := erase_supported r s v state.ready.model (fun eq => gone (eq ▸ root)) before
      simpa only [cleanup,flag,ite_true] using ih (erase r s v) current keep levels.2 tail.2 supported

end DynamicLexBFS.OrdinaryBFSDeletionLinkStorage
