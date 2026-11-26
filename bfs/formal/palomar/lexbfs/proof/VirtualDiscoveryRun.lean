module
public import VirtualDiscoveryGraph

@[expose] public section

/-! Build the concrete tree by scanning outgoing rows in the computed
search order. Node creation occurs on first discovery, before the node's
own pop; the initial root is already present. -/
namespace DynamicLexBFS.VirtualDiscoveryRun
open Completion ActualDistances IndexedCost VirtualTree VirtualDiscovery
variable {α : Type} [DecidableEq α]

def run (r : α) (succ : α → List α) : List α → State α → State α × Nat
  | [], state => (state,0)
  | p :: ps, state =>
    let row := VirtualDiscoveryRow.run r p (succ p) state
    let rest := run r succ ps row.1
    (rest.1,row.2+rest.2+1)

theorem correct_cost (E : α → α → Bool) (r : α) (V pre suffix : List α)
    (succ : α → List α) (state : State α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ suffix))
    (hd : ShortestOn E r (pre ++ suffix) d) (hm : Model r state) (hreal : Real r state)
    (hp : parent r state = ParentState.first E r pre)
    (hs : SettledLevels.Ready r (parent r state) (fields r state) d)
    (he : ∀ p w, w ∈ succ p ↔ E p w = true) :
    Model r (run r succ suffix state).1 ∧ Real r (run r succ suffix state).1 ∧
      parent r (run r succ suffix state).1 = ParentState.first E r (pre ++ suffix) ∧
      SettledLevels.Ready r (parent r (run r succ suffix state).1) (fields r (run r succ suffix state).1) d ∧
      (run r succ suffix state).2 ≤ 39*mass (fun p => (succ p).length) suffix+suffix.length := by
  induction suffix generalizing pre state with
  | nil =>
    simp only [List.append_nil] at *
    exact ⟨hm,hreal,hp,hs,by simp [run,mass]⟩
  | cons p ps ih =>
    let row := VirtualDiscoveryRow.run r p (succ p) state
    have hc := VirtualDiscoveryGraph.row_correct_cost E r p V pre ps (succ p) state d hr hn ho hd hm hreal hp hs (he p)
    have ho' : RootedOrder E r V ((pre ++ [p]) ++ ps) := by
      simpa only [List.append_assoc,List.singleton_append] using ho
    have hd' : ShortestOn E r ((pre ++ [p]) ++ ps) d := by
      simpa only [List.append_assoc,List.singleton_append] using hd
    have hi := ih (pre ++ [p]) row.1 ho' hd' hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1
    refine ⟨hi.1,hi.2.1,?_,hi.2.2.2.1,?_⟩
    · change parent r (run r succ ps row.1).1 = _
      simpa only [List.append_assoc,List.singleton_append] using hi.2.2.1
    · change row.2+(run r succ ps row.1).2+1 ≤ _
      have hrow := hc.2.2.2.2
      have hrest := hi.2.2.2.2
      change row.2 ≤ 39*(succ p).length at hrow
      simp only [mass,List.length_cons]
      omega

end DynamicLexBFS.VirtualDiscoveryRun
