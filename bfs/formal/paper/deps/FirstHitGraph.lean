module
public import FirstHitReady

@[expose] public section

/-! Instantiate the first-hit distance and visited-parent conditions from
a valid computed order. These properties are derived from actual replay
and shortest distances, rather than supplied first-hit output values. -/
namespace DynamicLexBFS.FirstHitGraph
open Completion ActualDistances ParentDistanceFacts FirstHitStore
variable {α : Type} [DecidableEq α]

theorem first_hit_distance (E : α → α → Bool) (r p w : α) (V pre tail : List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ p :: tail))
    (hd : ShortestOn E r (pre ++ p :: tail) d) (hw : w ≠ r)
    (hp : ParentState.first E r pre w = none) (he : E p w = true) : d w = d p+1 := by
  have hfirst : ParentState.first E r (pre ++ [p]) w = some p := by
    rw [← ParentState.hit_correct E r p pre]
    simp [ParentState.hit,hw,hp,he]
  have horder : RootedOrder E r V ((pre ++ [p]) ++ tail) := by
    simpa only [List.append_assoc,List.singleton_append] using ho
  have hdist : ShortestOn E r ((pre ++ [p]) ++ tail) d := by
    simpa only [List.append_assoc,List.singleton_append] using hd
  exact prefix_distance E r w p V (pre ++ [p]) tail d hr hn horder hdist hfirst

theorem visited_has_parent (E : α → α → Bool) (r p : α) (V pre tail : List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V (pre ++ p :: tail))
    (hd : ShortestOn E r (pre ++ p :: tail) d) :
    ∀ v ∈ pre ++ [p], v ≠ r → ∃ q, ParentState.first E r pre v = some q := by
  intro v hv hvr
  rcases List.mem_append.mp hv with hpre | hlast
  · have hfull : v ∈ pre ++ p :: tail := List.mem_append_left _ hpre
    obtain ⟨q,hq,_⟩ := parent_distance E r V (pre ++ p :: tail) d hr hn ho hd v hfull hvr
    rw [PrefixLevels.first_prefix E r V pre (p :: tail) ho v hpre] at hq
    exact ⟨q,hq⟩
  · have he : v = p := List.mem_singleton.mp hlast
    subst v
    obtain ⟨q,hq,hfirst⟩ := AuxStep.parent_in_prefix E r p V pre tail ho hvr
    exact ⟨q,PrefixLevels.first_prefix_of_parent E r p q pre (p :: tail) hfirst hq⟩

theorem popped_level (E : α → α → Bool) (r p : α) (V pre tail : List α) (d : α → Nat)
    (position : PositionStore.Store α) (T : Nat) (state : State α)
    (ho : RootedOrder E r V (pre ++ p :: tail)) (hd : ShortestOn E r (pre ++ p :: tail) d)
    (hv : view position T state = ParentState.first E r pre)
    (hready : SettledLevels.Ready r (view position T state) state.fields d) :
    state.fields.level p = some (d p) := by
  by_cases hp : p = r
  · subst p
    have hz := PrefixLevels.root_zero E r (pre ++ r :: tail) d (by simp) hd
    simpa only [hz] using hready.1
  · obtain ⟨q,hq,hfirst⟩ := AuxStep.parent_in_prefix E r p V pre tail ho hp
    have hpre := PrefixLevels.first_prefix_of_parent E r p q pre (p :: tail) hfirst hq
    apply hready.2 p q
    rw [hv]
    exact hpre

end DynamicLexBFS.FirstHitGraph
