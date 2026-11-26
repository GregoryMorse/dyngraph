module
public import VirtualCleanupInvariant

@[expose] public section

/-! Reverse cleanup executes only leaf-safe removals and projects exactly
to the logical cleanup already used in selective update correctness. Old
ranks and specification lists are proof inputs, never execution inputs. -/
namespace DynamicLexBFS.VirtualCleanupRun
open VirtualTree VirtualCleanupInvariant
variable {α : Type} [DecidableEq α]

def run (r : α) (visited : α → Bool) : List α → State α → State α × Nat
  | [], state => (state,0)
  | v :: vs, state =>
    if visited v then
      let rest := run r visited vs state
      (rest.1,rest.2+1)
    else
      let erased := VirtualCleanupStep.erase r state v
      let rest := run r visited vs erased.1
      (rest.1,erased.2+rest.2+1)

theorem correct_cost (r : α) (visited : α → Bool) (rank : α → Nat) (selected remaining : List α)
    (state : State α) (hm : Invariant r rank selected remaining state) (hr : r ∈ selected)
    (hv : IndexedReach.Seen visited selected)
    (hs : remaining.Pairwise (fun a b => rank b < rank a)) :
    Invariant r rank selected [] (run r visited remaining state).1 ∧
      fields r (run r visited remaining state).1 =
        (FirstHitCleanup.run visited remaining (fields r state)).1 ∧
      (run r visited remaining state).2 ≤ 31*remaining.length := by
  induction remaining generalizing state with
  | nil => exact ⟨hm,rfl,by simp [run]⟩
  | cons v vs ih =>
    have hsTail := (List.pairwise_cons.mp hs).2
    by_cases hvisit : visited v = true
    · have hi := ih state (skip r v rank selected vs state hm ((hv v).mp hvisit)) hsTail
      simp only [run,FirstHitCleanup.run,ite_eq_left hvisit]
      refine ⟨hi.1,hi.2.1,?_⟩
      have hcost := hi.2.2
      simp only [List.length_cons]
      omega
    · have hdead : v ∉ selected := fun hmem => hvisit ((hv v).mpr hmem)
      have hvr : v ≠ r := fun he => hdead (he ▸ hr)
      have hleaf := leaf r v rank selected vs state hm hr hdead hs
      have he := VirtualCleanupStep.correct_cost r state v hm.valid hvr hleaf
      have hnext := erased r v rank selected vs state (VirtualCleanupStep.erase r state v).1 hm hdead hs he.1
      have hi := ih (VirtualCleanupStep.erase r state v).1 hnext hsTail
      simp only [run,FirstHitCleanup.run,ite_eq_right hvisit]
      refine ⟨hi.1,?_,?_⟩
      · rw [hi.2.1,he.1.fields]
      · have hcost := hi.2.2
        have herase := he.2
        simp only [List.length_cons]
        omega

end DynamicLexBFS.VirtualCleanupRun
