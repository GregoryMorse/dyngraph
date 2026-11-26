module
public import CircularDiscoveryRow
public import VirtualDiscoveryRun

@[expose] public section

/-! Discovery follows the computed rooted order. The graph/order invariant
derives each pivot's presence before its row is scanned; no ready-pivot
schedule or future tree is supplied to the executable loop. -/
namespace DynamicLexBFS.CircularDiscoveryRun
open Completion ActualDistances CircularTree
variable {α : Type} [DecidableEq α]

def run (r : α) (succ : α → List α) : List α → State α → State α × Nat
  | [], state => (state,0)
  | p :: ps, state =>
    let row := CircularDiscoveryRow.run r p (succ p) state
    let rest := run r succ ps row.1
    (rest.1,row.2+rest.2+1)

theorem refines (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (succ : α → List α) (d : α → Nat) (state : State α) (reference : VirtualTree.State α)
    (hroot : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ suffix))
    (hd : ShortestOn E r (pre ++ suffix) d)
    (hr : Related r state reference) (hm : VirtualTree.Model r reference)
    (hreal : VirtualDiscovery.Real r reference)
    (hp : VirtualTree.parent r reference = ParentState.first E r pre)
    (hs : SettledLevels.Ready r (VirtualTree.parent r reference) (VirtualTree.fields r reference) d)
    (he : ∀ p w, w ∈ succ p ↔ E p w = true) :
    Related r (run r succ suffix state).1 (VirtualDiscoveryRun.run r succ suffix reference).1 ∧
      (run r succ suffix state).2 ≤ 4*(VirtualDiscoveryRun.run r succ suffix reference).2 := by
  induction suffix generalizing pre state reference with
  | nil => exact ⟨hr,by simp [run,VirtualDiscoveryRun.run]⟩
  | cons p ps ih =>
    let row := CircularDiscoveryRow.run r p (succ p) state
    let oldRow := VirtualDiscoveryRow.run r p (succ p) reference
    have hlevel := VirtualDiscoveryGraph.popped_level E r p V pre ps reference d ho hd hp hs
    have hpresent := (hm.level_present p).mp ⟨d p,hlevel⟩
    have hc := CircularDiscoveryRow.refines r p (succ p) state reference hr hm hreal hpresent
    have hv := VirtualDiscoveryGraph.row_correct_cost E r p V pre ps (succ p) reference d hroot hn ho hd hm hreal hp hs (he p)
    have ho' : RootedOrder E r V ((pre ++ [p]) ++ ps) := by
      simpa only [List.append_assoc,List.singleton_append] using ho
    have hd' : ShortestOn E r ((pre ++ [p]) ++ ps) d := by
      simpa only [List.append_assoc,List.singleton_append] using hd
    have hi := ih (pre ++ [p]) row.1 oldRow.1 ho' hd' hc.1 hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
    refine ⟨hi.1,?_⟩
    change row.2+(run r succ ps row.1).2+1 ≤
      4*(oldRow.2+(VirtualDiscoveryRun.run r succ ps oldRow.1).2+1)
    have hb : row.2 ≤ 4*oldRow.2 := hc.2
    have hrest := hi.2
    omega

end DynamicLexBFS.CircularDiscoveryRun
