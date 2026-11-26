module
public import CircularFirstHit
public import VirtualFirstHitRow

@[expose] public section

/-! Compose selective circular first hits over one adjacency row. Valid
intermediate reference states and retained pivot presence are obtained
from the existing first-hit theorem at each executed step. -/
namespace DynamicLexBFS.CircularFirstHitRow
open CircularFirstHit
variable {α : Type} [DecidableEq α]

def run (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool) (p : α) :
    List α → State α → State α × Nat
  | [], state => (state,0)
  | v :: vs, state =>
    let next := step r position T visited p v state
    let rest := run r position T visited p vs next.1
    (rest.1,next.2+rest.2+1)

theorem refines (r : α) (position : PositionStore.Store α) (T : Nat) (visited : α → Bool)
    (p : α) (neighbors : List α) (state : State α) (reference : VirtualFirstHit.State α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference.tree)
    (hroot : visited r = true) (hp : visited p = true) (hpr : p ≠ r)
    (hcut : PrefixVisited.prefixFlag position T r = true) (hactive : reference.tree.present p = true) :
    Related r (run r position T visited p neighbors state).1
      (VirtualFirstHitRow.run r position T visited p neighbors reference).1 ∧
      (run r position T visited p neighbors state).2 ≤
        4*(VirtualFirstHitRow.run r position T visited p neighbors reference).2 := by
  induction neighbors generalizing state reference with
  | nil => exact ⟨hr,by simp [run,VirtualFirstHitRow.run]⟩
  | cons v vs ih =>
    let next := step r position T visited p v state
    let oldNext := VirtualFirstHit.step r position T visited p v reference
    have hc := CircularFirstHit.refines r position T visited p v state reference hr hm hroot
    have hv := VirtualFirstHit.correct_cost r position T visited p v reference hm hroot hp hpr hcut hactive
    have ha := VirtualFirstHit.pivot_present r position T visited p v reference hm hroot hp hpr hcut hactive
    have hi := ih next.1 oldNext.1 hc.1 hv.1 ha
    refine ⟨hi.1,?_⟩
    change next.2+(run r position T visited p vs next.1).2+1 ≤
      4*(oldNext.2+(VirtualFirstHitRow.run r position T visited p vs oldNext.1).2+1)
    have hb : next.2 ≤ 4*oldNext.2 := hc.2
    have hrest := hi.2
    omega

end DynamicLexBFS.CircularFirstHitRow
