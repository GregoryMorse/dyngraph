module
public import OrdinaryBFSDeletionFirstParents
public import OrdinaryBFSDeletionFirstLevels

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The two indexing directions, first-layer metric,
earliest parents and actual stored levels hold of one guarded run. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionFirstState
open OrdinaryBFSState OrdinaryBFSFirstLayerTree OrdinaryBFSFirstLayerMetric
open OrdinaryBFSDeletionEntry OrdinaryBFSDeletionFirstInputs OrdinaryBFSDeletionFirstWindow
open OrdinaryBFSDeletionDispatch OrdinaryBFSDeletionRepairState OrdinaryBFSNumberingSweep
open OrdinaryBFSDeletionFirstParents OrdinaryBFSDeletionFirstLevels
open OrdinaryBFSDeletionRepairWindow
open ArxivBFSBridge
variable {α : Type} [DecidableEq α]

theorem first_joint_state (E : α → α → Bool) (r x y : α) (old : State α)
    (valid : Valid E r old) (tree : VirtualTree.State α) (linked : Linked r old tree)
    (sizes : α → Nat) (counts : ∀ p, sizes p = (old.children p).length)
    (pred : α → List α) (rows : ∀ b a, a ∈ pred b ↔ Dynamic.update false E x y a b = true)
    (edge : old.parent y = some x) :
    ∃ start out, firstRepair old r tree sizes x y pred = some (.running start out) ∧
      FirstFacts r x y old pred start ∧ TreeReady r out.body ∧ Pending start.scan out.body ∧
      Prefix start.numbering out.body.numbering (old.order.take start.window.last ++ out.written) ∧
      (∀ v, v ∈ out.written ↔ AtDistance (Dynamic.update false E x y) r v start.depth) ∧
      (∀ v, v ∈ old.order.take start.window.last ++ out.written ↔
        ∃ d, d ≤ start.depth ∧ AtDistance (Dynamic.update false E x y) r v d) ∧
      (∀ v, out.body.tree.level v =
        if v ∈ out.written then some start.depth else (guardState old).level v) ∧
      (∀ v ∈ out.written, ∃ p, p ∈ old.order.take start.window.last ∧
        VirtualTree.parent r out.body.tree v = some p ∧ Dynamic.update false E x y p v = true ∧
        ∀ q ∈ old.order.take start.window.last, Dynamic.update false E x y q v = true →
          old.order.idxOf p ≤ old.order.idxOf q) := by
  obtain ⟨start,out,returned,facts,ready,pending,numbered,layer,covered,parents⟩ :=
    first_layer_with_parents E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨sameStart,sameOut,levelsReturned,levels⟩ :=
    first_stored_levels E r x y old valid tree linked sizes counts pred rows edge
  obtain ⟨startEq,outEq⟩ := FirstResult.running.inj (Option.some.inj (returned.symm.trans levelsReturned))
  subst sameStart
  subst sameOut
  exact ⟨start,out,returned,facts,ready,pending,numbered,layer,covered,levels,parents⟩

theorem first_components (old : State α) (r x y : α) (tree : VirtualTree.State α)
    (sizes : α → Nat) (pred : α → List α) (start : Active α) (out : Result α)
    (returned : firstRepair old r tree sizes x y pred = some (.running start out)) :
    prepare old r tree sizes x y pred = some (.repair start) ∧
      runWindow r start.depth start.scan
        (start.window.last+1-start.window.first) start.window.first (initialBody start) = some out := by
  cases entered : prepare old r tree sizes x y pred with
  | none => simp [firstRepair,entered] at returned
  | some action =>
    cases action with
    | unchanged => simp [firstRepair,entered] at returned
    | repair actual =>
      cases swept : runWindow r actual.depth actual.scan
          (actual.window.last+1-actual.window.first) actual.window.first (initialBody actual) with
      | none => simp [firstRepair,entered,swept] at returned
      | some result =>
        have eq : FirstResult.running actual result = .running start out := by
          simpa [firstRepair,entered,swept] using returned
        obtain ⟨a,b⟩ := FirstResult.running.inj eq
        subst actual
        subst result
        exact ⟨rfl,swept⟩

end DynamicLexBFS.OrdinaryBFSDeletionFirstState
