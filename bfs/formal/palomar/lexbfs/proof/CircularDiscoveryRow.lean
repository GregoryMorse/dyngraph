module
public import CircularDiscovery
public import VirtualDiscoveryRow

@[expose] public section

/-! Every actual outgoing adjacency visit executes the indexed discovery
procedure; the induction derives the next valid reference state and pivot
presence from the existing discovery correctness theorem. -/
namespace DynamicLexBFS.CircularDiscoveryRow
open CircularTree
variable {α : Type} [DecidableEq α]

def run (r p : α) : List α → State α → State α × Nat
  | [], state => (state,0)
  | w :: ws, state =>
    let next := CircularDiscovery.hit r p w state
    let rest := run r p ws next.1
    (rest.1,next.2+rest.2+1)

theorem refines (r p : α) (neighbors : List α) (state : State α) (reference : VirtualTree.State α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference)
    (hreal : VirtualDiscovery.Real r reference) (hp : reference.present p = true) :
    Related r (run r p neighbors state).1 (VirtualDiscoveryRow.run r p neighbors reference).1 ∧
      (run r p neighbors state).2 ≤ 4*(VirtualDiscoveryRow.run r p neighbors reference).2 := by
  induction neighbors generalizing state reference with
  | nil => exact ⟨hr,by simp [run,VirtualDiscoveryRow.run]⟩
  | cons w ws ih =>
    let next := CircularDiscovery.hit r p w state
    let oldNext := VirtualDiscovery.hit r p w reference
    have hc := CircularDiscovery.refines r p w state reference hr hm
    have hv := VirtualDiscovery.correct_cost r p w reference hm hreal hp
    obtain ⟨n,hn⟩ := (hm.level_present p).mpr hp
    have hl : oldNext.1.level p = some n := hv.1.pivot_level.trans hn
    have hpnext := (hv.1.valid.level_present p).mp ⟨n,hl⟩
    have hi := ih next.1 oldNext.1 hc.1 hv.1.valid hv.1.real hpnext
    refine ⟨hi.1,?_⟩
    change next.2+(run r p ws next.1).2+1 ≤
      4*(oldNext.2+(VirtualDiscoveryRow.run r p ws oldNext.1).2+1)
    have hb : next.2 ≤ 4*oldNext.2 := hc.2
    have hrest := hi.2
    omega

end DynamicLexBFS.CircularDiscoveryRow
