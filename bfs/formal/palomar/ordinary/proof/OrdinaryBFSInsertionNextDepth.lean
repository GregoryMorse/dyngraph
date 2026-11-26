module
public import OrdinaryBFSInsertionStop

@[expose] public section

set_option autoImplicit false

/-! BFS:25 and BFS:revised:level_access. The outer test can request
another sweep only when the next distance exists. The caller proves
that an occupied pending bucket, even a monitor-only bucket, witnesses
a vertex at that distance from the actual scan trace. -/
namespace DynamicLexBFS.OrdinaryBFSInsertionNextDepth
open OrdinaryBFSState OrdinaryBFSNumberingSweep OrdinaryBFSInsertionQueues
open OrdinaryBFSInsertionBounds OrdinaryBFSInsertionCardinality OrdinaryBFSInsertionStop
open OrdinaryBFSFirstLayerMetric Completion
variable {α : Type} [DecidableEq α]

theorem continuing_has_next (E : α → α → Bool) (r : α) (old : State α) (valid : Valid E r old)
    (x y : α) (write depth : Nat) (newNode : Bool) (done written : List α)
    (t : OrdinaryBFSParentBody.State α)
    (numbered : Prefix (fromState old write) t.numbering (done ++ written))
    (through : ∀ v, v ∈ done ++ written ↔ ∃ d ≤ depth, AtDistance (Dynamic.update true E x y) r v d)
    (marked : Marked t.queues)
    (pending : ∀ p, t.queues.later p ≠ none → ∃ v, AtDistance (Dynamic.update true E x y) r v (depth+1))
    (continues : decideExit newNode t.queues.laterPending (done ++ written).length t.numbering.indexSize
        t.numbering.readSize done.length = .keepGoing) :
    ∃ v, AtDistance (Dynamic.update true E x y) r v (depth+1) := by
  let G := Dynamic.update true E x y
  apply Classical.byContradiction
  intro noNext
  have complete (v : α) (reached : Reachable G r v) : v ∈ done ++ written := by
    obtain ⟨d,metric⟩ := shortest_from_reachable G r v reached
    by_cases within : d ≤ depth
    · exact (through v).mpr ⟨d,within,metric⟩
    · exact False.elim (noNext (shortest_prefix G r (depth+1) d v metric (by omega)))
  have oldCovered : old.order ⊆ done ++ written := fun v mem =>
    complete v (ArxivBFSMonotonic.insertion_reach E r x y v ((valid.view.bfs.2.2.1 v).mpr mem))
  have forward := (forward_size_complete E r old valid write t.numbering (done ++ written) numbered).2.mpr oldCovered
  have enough := valid.view.bfs.2.1.length_le_of_subset oldCovered
  have reverse : (done ++ written).length = t.numbering.readSize :=
    (numbered.readSize.trans (Nat.max_eq_right enough)).symm
  have permitted : ¬ (t.queues.laterPending = true ∨ (newNode = true ∧ (done ++ written).length ≠ t.numbering.indexSize)) := by
    intro test
    rcases test with active | ⟨_,different⟩
    · obtain ⟨p,queued⟩ := marked.laterExact.mp active
      exact noNext (pending p queued)
    · exact different forward
  rw [decideExit,ite_eq_right permitted,ite_eq_left reverse] at continues
  cases continues

end DynamicLexBFS.OrdinaryBFSInsertionNextDepth

