module
public import VirtualFirstHit
public import FirstHitRow

@[expose] public section

/-! Execute raw-tree edits across one actual adjacency row. The logical
projection follows the existing field program; the concrete pivot stays
present after every intermediate step, with no supplied future states. -/
namespace DynamicLexBFS.VirtualFirstHitRow
open VirtualFirstHit
variable {α : Type} [DecidableEq α]

def run (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool) (p : α) :
    List α → State α → State α × Nat
  | [], state => (state,0)
  | v :: vs, state =>
    let next := step r position T visited p v state
    let rest := run r position T visited p vs next.1
    (rest.1,next.2+rest.2+1)

theorem correct_cost (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p : α) (neighbors : List α) (state : State α) (hm : VirtualTree.Model r state.tree)
    (hr : visited r = true) (hp : visited p = true) (hpr : p ≠ r)
    (hcut : PrefixVisited.prefixFlag position T r = true) (hactive : state.tree.present p = true) :
    VirtualTree.Model r (run r position T visited p neighbors state).1.tree ∧
      project r (run r position T visited p neighbors state).1 =
        (FirstHitRow.run position T visited p neighbors (project r state)).1 ∧
      (run r position T visited p neighbors state).1.tree.present p = true ∧
      (run r position T visited p neighbors state).2 ≤ 47*neighbors.length := by
  induction neighbors generalizing state with
  | nil => exact ⟨hm,rfl,hactive,by simp [run]⟩
  | cons v vs ih =>
    have hs := VirtualFirstHit.correct_cost r position T visited p v state hm hr hp hpr hcut hactive
    have ha := pivot_present r position T visited p v state hm hr hp hpr hcut hactive
    have hi := ih (step r position T visited p v state).1 hs.1 ha
    refine ⟨hi.1,?_,hi.2.2.1,?_⟩
    · change project r (run r position T visited p vs (step r position T visited p v state).1).1 = _
      rw [hi.2.1,hs.2.1]
      rfl
    · change (step r position T visited p v state).2 +
        (run r position T visited p vs (step r position T visited p v state).1).2+1 ≤ _
      have hc := hs.2.2
      have ht := hi.2.2.2
      simp only [List.length_cons]
      omega

end DynamicLexBFS.VirtualFirstHitRow
