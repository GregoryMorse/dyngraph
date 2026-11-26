module
public import VirtualDiscoveryRow

@[expose] public section

/-! Derive the discovery pivot's level and the first-hit distance rule
from the computed rooted order. No future parents or levels are inputs
to the executable row. -/
namespace DynamicLexBFS.VirtualDiscoveryGraph
open Completion ActualDistances VirtualTree VirtualDiscovery
variable {α : Type} [DecidableEq α]

theorem popped_level (E : α → α → Bool) (r p : α) (V pre tail : List α)
    (state : State α) (d : α → Nat) (ho : RootedOrder E r V (pre ++ p :: tail))
    (hd : ShortestOn E r (pre ++ p :: tail) d)
    (hp : parent r state = ParentState.first E r pre)
    (hs : SettledLevels.Ready r (parent r state) (fields r state) d) : state.level p = some (d p) := by
  by_cases hpr : p = r
  · subst p
    have hz := PrefixLevels.root_zero E r (pre ++ r :: tail) d (by simp) hd
    simpa only [fields,hz] using hs.1
  · obtain ⟨q,hq,hfirst⟩ := AuxStep.parent_in_prefix E r p V pre tail ho hpr
    have hpre := PrefixLevels.first_prefix_of_parent E r p q pre (p :: tail) hfirst hq
    apply hs.2 p q
    rw [hp]
    exact hpre

theorem row_correct_cost (E : α → α → Bool) (r p : α) (V pre tail neighbors : List α)
    (state : State α) (d : α → Nat) (hr : r ∈ V) (hn : V.Nodup)
    (ho : RootedOrder E r V (pre ++ p :: tail)) (hd : ShortestOn E r (pre ++ p :: tail) d)
    (hm : Model r state) (hreal : Real r state)
    (hparent : parent r state = ParentState.first E r pre)
    (hs : SettledLevels.Ready r (parent r state) (fields r state) d)
    (he : ∀ w, w ∈ neighbors ↔ E p w = true) :
    Model r (VirtualDiscoveryRow.run r p neighbors state).1 ∧
      Real r (VirtualDiscoveryRow.run r p neighbors state).1 ∧
      parent r (VirtualDiscoveryRow.run r p neighbors state).1 = ParentState.first E r (pre ++ [p]) ∧
      SettledLevels.Ready r (parent r (VirtualDiscoveryRow.run r p neighbors state).1)
        (fields r (VirtualDiscoveryRow.run r p neighbors state).1) d ∧
      (VirtualDiscoveryRow.run r p neighbors state).2 ≤ 39*neighbors.length := by
  have hp := popped_level E r p V pre tail state d ho hd hparent hs
  have hdist : ∀ w ∈ neighbors, w ≠ r → parent r state w = none → d w = d p+1 := by
    intro w hmem hwr hnone
    rw [hparent] at hnone
    exact FirstHitGraph.first_hit_distance E r p w V pre tail d hr hn ho hd hwr hnone ((he w).mp hmem)
  have hc := VirtualDiscoveryRow.correct_cost r p neighbors state d hm hreal hs hp hdist
  refine ⟨hc.1.valid,hc.1.real,?_,hc.1.ready,hc.2⟩
  rw [hc.1.parents,hparent,FirstHitFold.first E r p pre neighbors he]

end DynamicLexBFS.VirtualDiscoveryGraph
