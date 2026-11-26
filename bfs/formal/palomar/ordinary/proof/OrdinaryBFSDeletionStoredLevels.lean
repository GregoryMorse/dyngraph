module
public import OrdinaryBFSDeletionLayerCoverage
public import OrdinaryBFSDeletionWindowLevels

@[expose] public section

set_option autoImplicit false

/-! BFS:28. The written prefix stores the updated shortest distances.
Before a vertex is written, its label is still the old one. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionStoredLevels
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSDeletionPrescan
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionFirstLayer
open OrdinaryBFSDeletionRepairState OrdinaryBFSDeletionDispatch ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

structure StoredLevels (G : α → α → Bool) (r : α) (old : State α) (s : Body α) (done : List α) : Prop where
  seen : ∀ v ∈ done, ∀ d, AtDistance G r v d → s.tree.level v = some d
  fresh : ∀ v, v ∉ done → s.tree.level v = (guardState old).level v

def DepthOrder (G : α → α → Bool) (r u v : α) : Prop :=
  ∀ j k, AtDistance G r u j → AtDistance G r v k → j ≤ k

omit [DecidableEq α] in
theorem append_depth_order (G : α → α → Bool) (r : α) (done emitted : List α) (depth : Nat)
    (order : done.Pairwise (DepthOrder G r))
    (covered : ∀ v ∈ done, ∃ k, k ≤ depth ∧ AtDistance G r v k)
    (written : ∀ v ∈ emitted, AtDistance G r v (depth+1)) :
    (done ++ emitted).Pairwise (DepthOrder G r) := by
  refine List.pairwise_append.mpr ⟨order,?_,?_⟩
  · apply List.pairwise_iff_getElem.mpr
    intro a b ha hb _ j k ju kv
    exact Nat.le_trans (ju.2 _ (written _ (List.getElem_mem ha)).1)
      ((written _ (List.getElem_mem hb)).2 _ kv.1)
  · intro u hu v hv j k ju kv
    obtain ⟨l,early,atL⟩ := covered u hu
    exact Nat.le_trans (ju.2 _ atL.1)
      (Nat.le_trans (by omega : l ≤ depth+1) ((written v hv).2 _ kv.1))

theorem written_levels (G : α → α → Bool) (r : α) (old : State α) (s next : Body α)
    (done emitted : List α) (depth : Nat) (prior : StoredLevels G r old s done)
    (level : ∀ v, next.tree.level v = if v ∈ emitted then some (depth+1) else s.tree.level v)
    (emission : ∀ v ∈ emitted, AtDistance G r v (depth+1)) :
    StoredLevels G r old next (done ++ emitted) := by
  refine ⟨?_,?_⟩
  · intro v hv d distance
    rw [level v]
    by_cases new : v ∈ emitted
    · have metric := emission v new
      have same := Nat.le_antisymm (metric.2 _ distance.1) (distance.2 _ metric.1)
      simp [new,same]
    · rw [ite_eq_right new]
      exact prior.seen v ((List.mem_append.mp hv).resolve_right new) d distance
  · intro v fresh
    rw [level v,ite_eq_right (fun h => fresh (List.mem_append_right _ h))]
    exact prior.fresh v (fun h => fresh (List.mem_append_left _ h))

end DynamicLexBFS.OrdinaryBFSDeletionStoredLevels
