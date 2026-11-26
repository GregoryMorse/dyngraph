module
public import OrdinaryBFSDeletionExecuteLayer

@[expose] public section

set_option autoImplicit false

/-! BFS:28. A completed owner row stays exact as the numbering prefix
grows. A row in a later owner layer retains only entries of its old row. -/
namespace DynamicLexBFS.OrdinaryBFSDeletionCompletedRows
open OrdinaryBFSState OrdinaryBFSFirstLayerMetric OrdinaryBFSDeletionPrescan
open OrdinaryBFSDeletionLayerCoverage OrdinaryBFSDeletionWindowRows OrdinaryBFSDeletionDispatch
open OrdinaryBFSDeletionRepairState OrdinaryBFSParentLoop OrdinaryBFSInsertionOwnerRows
open OrdinaryBFSNumberingSweep OrdinaryBFSFirstLayerParents ArxivBFSBridge Completion
variable {α : Type} [DecidableEq α]

def CompletedRows (G : α → α → Bool) (r : α) (s : Body α) (done : List α) (depth : Nat) : Prop :=
  ∀ p k, k < depth → AtDistance G r p k → PrefixRow r s.tree done p

def FutureRows (G : α → α → Bool) (r : α) (old : State α) (s : Body α) (depth : Nat) : Prop :=
  ∀ p k, depth ≤ k → AtDistance G r p k → ∃ row, ChildRow r s.tree p row ∧ row.Sublist (old.children p)

theorem extend_completed_rows (G : α → α → Bool) (r y : α) (old : State α) (s : Body α)
    (done : List α) (i fuel depth : Nat) (out : Result α)
    (facts : LayerFacts G r y old s done i fuel depth) (prior : CompletedRows G r s done depth)
    (unique : (done ++ out.written).Nodup)
    (parents : ∀ v ∈ out.written, ∃ p, AtDistance G r p depth ∧ VirtualTree.parent r out.body.tree v = some p)
    (frame : ∀ v, v ∉ out.written → VirtualTree.parent r out.body.tree v = VirtualTree.parent r s.tree v)
    (completed : ∀ p, OwnerInWindow s i fuel p → PrefixRow r out.body.tree out.written p)
    (preserved : ∀ p row, ChildRow r s.tree p row → (∀ v ∈ row, Below old.parent y v → s.excluded v = true) →
      ¬ OwnerInWindow s i fuel p → ChildRow r out.body.tree p row) :
    CompletedRows G r out.body (done ++ out.written) (depth+1) := by
  have stable (v : α) (mem : v ∈ done) := frame v (fun new =>
    (List.nodup_append.mp unique).2.2 v mem v new rfl)
  intro p k hi metric
  change ChildRow r out.body.tree p ((done ++ out.written).filter _)
  rw [List.filter_append]
  by_cases ownerDepth : k = depth
  · subst k
    have owner := (facts.owners p).2 metric
    have noOld : done.filter (fun v => decide (VirtualTree.parent r out.body.tree v = some p)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v mem selected
      apply facts.frozen v mem p owner
      have chosen := of_decide_eq_true selected
      rwa [stable v mem] at chosen
    rw [noOld,List.nil_append]
    exact completed p owner
  · have strict : k < depth := by omega
    have notOwner : ¬ OwnerInWindow s i fuel p := by
      intro owner
      have bound := ((facts.owners p).1 owner).2 _ metric.1
      omega
    have noNew : out.written.filter (fun v => decide (VirtualTree.parent r out.body.tree v = some p)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v mem selected
      have chosen := of_decide_eq_true selected
      obtain ⟨q,qDepth,qParent⟩ := parents v mem
      have eq := Option.some.inj (qParent.symm.trans chosen)
      have bound := (eq ▸ qDepth : AtDistance G r p depth).2 _ metric.1
      omega
    have oldFilter : done.filter (fun v => decide (VirtualTree.parent r out.body.tree v = some p)) =
        done.filter (fun v => decide (VirtualTree.parent r s.tree v = some p)) := by
      apply List.filter_congr
      intro v mem
      rw [stable v mem]
    rw [noNew,List.append_nil,oldFilter]
    exact preserved p _ (prior p k strict metric) (fun v mem inside =>
      (facts.excluded v).2 ⟨(List.mem_filter.mp mem).1,inside⟩) notOwner

theorem extend_future_rows (G : α → α → Bool) (r y : α) (old : State α) (s : Body α)
    (done : List α) (i fuel depth : Nat) (out : Result α)
    (facts : LayerFacts G r y old s done i fuel depth) (prior : FutureRows G r old s depth)
    (row : α → List α) (physical : ∀ p, ChildRow r s.tree p (row p))
    (untouched : ∀ p, ¬ OwnerInWindow s i fuel p → ∃ sub,
      ChildRow r out.body.tree p sub ∧ sub.Sublist (row p)) :
    FutureRows G r old out.body (depth+1) := by
  intro p k lo metric
  have notOwner : ¬ OwnerInWindow s i fuel p := by
    intro owner
    have bound := metric.2 _ ((facts.owners p).1 owner).1
    omega
  obtain ⟨before,stored,within⟩ := prior p k (by omega) metric
  obtain ⟨after,rowAfter,sub⟩ := untouched p notOwner
  have same := child_row_unique r s.tree p (row p) before (physical p) stored
  rw [same] at sub
  exact ⟨after,rowAfter,sub.trans within⟩

end DynamicLexBFS.OrdinaryBFSDeletionCompletedRows
