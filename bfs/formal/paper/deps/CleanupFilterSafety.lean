module
public import VirtualCleanupRun

@[expose] public section

/-! Removing already-selected vertices from a cleanup traversal preserves
its support invariant. Every retained removal therefore remains leaf-safe. -/
namespace DynamicLexBFS.CleanupFilterSafety
open VirtualCleanupInvariant
variable {α : Type} [DecidableEq α]

theorem filter_invariant (r : α) (rank : α → Nat) (selected remaining : List α)
    (visited : α → Bool) (state : VirtualTree.State α)
    (hm : Invariant r rank selected remaining state) (hv : IndexedReach.Seen visited selected) :
    Invariant r rank selected (remaining.filter (fun v => !visited v)) state := by
  refine ⟨hm.valid,?_,hm.live_parent,hm.dead_before⟩
  intro v
  rw [hm.support v,List.mem_filter]
  by_cases hs : v ∈ selected
  · simp only [hs,true_or]
  · have hf : visited v = false := by
      cases hh : visited v with
      | false => rfl
      | true => exact False.elim (hs ((hv v).mp hh))
    simp only [hs,false_or,hf,Bool.not_false,and_true]

theorem filtered_correct (r : α) (rank : α → Nat) (selected remaining : List α)
    (visited : α → Bool) (state : VirtualTree.State α)
    (hm : Invariant r rank selected remaining state) (hr : r ∈ selected)
    (hv : IndexedReach.Seen visited selected)
    (hs : remaining.Pairwise (fun a b => rank b < rank a)) :
    Invariant r rank selected []
      (VirtualCleanupRun.run r visited (remaining.filter (fun v => !visited v)) state).1 := by
  exact (VirtualCleanupRun.correct_cost r visited rank selected _ state
    (filter_invariant r rank selected remaining visited state hm hv) hr hv (hs.filter _)).1

end DynamicLexBFS.CleanupFilterSafety
