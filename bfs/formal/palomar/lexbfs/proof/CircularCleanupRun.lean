module
public import CircularCleanupStep
public import VirtualCleanupRun

@[expose] public section

/-! Reverse cleanup is refined step by step. The reference invariant
derives each leaf condition and is preserved after the executed erasure;
neither leaf certificates nor replacement tree fields are runtime inputs. -/
namespace DynamicLexBFS.CircularCleanupRun
open VirtualCleanupInvariant
variable {α : Type} [DecidableEq α]

def run (r : α) (visited : α → Bool) : List α → CircularTree.State α → CircularTree.State α × Nat
  | [], state => (state,0)
  | v :: vs, state =>
    if visited v then
      let rest := run r visited vs state
      (rest.1,rest.2+1)
    else
      let erased := CircularCleanupStep.erase r state v
      let rest := run r visited vs erased.1
      (rest.1,erased.2+rest.2+1)

theorem refines (r : α) (visited : α → Bool) (rank : α → Nat) (selected remaining : List α)
    (state : CircularTree.State α) (reference : VirtualTree.State α)
    (hm : Invariant r rank selected remaining reference) (hroot : r ∈ selected)
    (hv : IndexedReach.Seen visited selected)
    (hs : remaining.Pairwise (fun a b => rank b < rank a))
    (hr : CircularTree.Related r state reference) :
    CircularTree.Related r (run r visited remaining state).1
      (VirtualCleanupRun.run r visited remaining reference).1 ∧
      (run r visited remaining state).2 ≤ 4*(VirtualCleanupRun.run r visited remaining reference).2 := by
  induction remaining generalizing state reference with
  | nil => exact ⟨hr,by simp [run,VirtualCleanupRun.run]⟩
  | cons v vs ih =>
    have hsTail := (List.pairwise_cons.mp hs).2
    by_cases hvisit : visited v = true
    · have hi := ih state reference (skip r v rank selected vs reference hm ((hv v).mp hvisit)) hsTail hr
      simp only [run,VirtualCleanupRun.run,ite_eq_left hvisit]
      refine ⟨hi.1,?_⟩
      have hb := hi.2
      omega
    · have hdead : v ∉ selected := fun hmem => hvisit ((hv v).mpr hmem)
      have hvr : v ≠ r := fun he => hdead (he ▸ hroot)
      have hleaf := leaf r v rank selected vs reference hm hroot hdead hs
      have he := VirtualCleanupStep.correct_cost r reference v hm.valid hvr hleaf
      have hnext := erased r v rank selected vs reference (VirtualCleanupStep.erase r reference v).1
        hm hdead hs he.1
      have hc := CircularCleanupStep.refines r state reference v hr hm.valid hvr
      have hi := ih (CircularCleanupStep.erase r state v).1 (VirtualCleanupStep.erase r reference v).1
        hnext hsTail hc.1
      simp only [run,VirtualCleanupRun.run,ite_eq_right hvisit]
      refine ⟨hi.1,?_⟩
      have hb := hi.2
      have hd := hc.2
      omega

end DynamicLexBFS.CircularCleanupRun
