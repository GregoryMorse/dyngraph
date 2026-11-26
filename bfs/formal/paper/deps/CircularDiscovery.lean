module
public import CircularTreeReparent
public import VirtualDiscovery

@[expose] public section

/-! A first outgoing discovery executes the circular reparenting program;
already-present vertices take the same no-change branch as the reference. -/
namespace DynamicLexBFS.CircularDiscovery
open CircularTree
variable {α : Type} [DecidableEq α]

def hit (r p w : α) (state : State α) : State α × Nat :=
  if state.present w then (state,2) else
    let changed := CircularTreeReparent.reparent r state p w
    (changed.1,changed.2+2)

theorem refines (r p w : α) (state : State α) (reference : VirtualTree.State α)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference) :
    Related r (hit r p w state).1 (VirtualDiscovery.hit r p w reference).1 ∧
      (hit r p w state).2 ≤ 4*(VirtualDiscovery.hit r p w reference).2 := by
  by_cases hw : reference.present w = true
  · simp only [hit,VirtualDiscovery.hit,hr.present,ite_eq_left hw]
    exact ⟨hr,by decide⟩
  · have hwr : w ≠ r := by
      intro he
      subst w
      exact hw hm.root_present
    have hc := CircularTreeReparent.reparent_refines r state reference p w hr hm hwr
    simp only [hit,VirtualDiscovery.hit,hr.present,ite_eq_right hw]
    refine ⟨hc.1,?_⟩
    have hb := hc.2
    omega

end DynamicLexBFS.CircularDiscovery
