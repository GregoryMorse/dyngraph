module
public import OrdinaryBFSVirtualTreeStorage
public import OrdinaryBFSDeletionFirstControl
public import OrdinaryBFSDeletionFirstRows

@[expose] public section

set_option autoImplicit false

/-! BFS:14 and S07.space_queries. The deletion preparation reads the
prescan and first window and then performs one supported tree detachment. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionEntryLinkStorage
open OrdinaryBFSVirtualTreeStorage OrdinaryBFSState OrdinaryBFSDeletionEntry
open OrdinaryBFSDeletionFirstControl OrdinaryBFSDeletionFirstRows
variable {α : Type} [DecidableEq α]

theorem prepare_supported (r x y : α) (old : State α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (pred : α → List α)
    (valid : VirtualTree.Model r tree) (before : TreeSupport r tree) (active : Active α)
    (ran : prepare old r tree sizes x y pred = some (.repair active)) (ends : Array Nat)
    (owned : VirtualTree.parent r tree y = some x) :
    TreeSupport r (initialSweep active ends).body.tree := by
  change TreeSupport r active.tree
  rw [prepared_tree old r x y tree sizes pred active ran]
  exact remove_edge_supported r tree x y valid before owned

end DynamicLexBFS.OrdinaryBFSDeletionEntryLinkStorage
