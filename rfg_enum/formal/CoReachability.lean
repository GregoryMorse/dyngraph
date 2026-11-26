module
public import PoolHeaderGraphs

@[expose] public section

set_option autoImplicit false

namespace ReducibleFlow.Formal

universe u p
variable {V : Type u}

def ReachesSelected (edges : V → V → Prop) (selected : V → Prop) (vertex : V) : Prop :=
  ∃ target, selected target ∧ Reach edges vertex target

theorem reaches_selected_self {edges : V → V → Prop} {selected : V → Prop} {vertex : V}
    (chosen : selected vertex) : ReachesSelected edges selected vertex :=
  ⟨vertex, chosen, Reach.refl⟩

theorem reaches_selected_path {edges : V → V → Prop} {selected : V → Prop} {first last : V}
    (path : Reach edges first last) (reached : ReachesSelected edges selected last) :
    ReachesSelected edges selected first := by
  obtain ⟨target, chosen, suffix⟩ := reached
  exact ⟨target, chosen, reach_trans path suffix⟩

theorem reaches_selected_predecessor {edges : V → V → Prop} {selected : V → Prop} {first last : V}
    (edge : edges first last) (reached : ReachesSelected edges selected last) :
    ReachesSelected edges selected first :=
  reaches_selected_path (reach_edge edge) reached

theorem co_reaching_no_incoming {edges : V → V → Prop} {selected : V → Prop} {first last : V}
    (outside : ¬ ReachesSelected edges selected first) (inside : ReachesSelected edges selected last) :
    ¬ edges first last := fun edge => outside (reaches_selected_predecessor edge inside)

theorem backward_closed_reach_restriction {edges : V → V → Prop} {region : V → Prop}
    (closed : ∀ first last, edges first last → region last → region first)
    {first last : V} (path : Reach edges first last) (insideLast : region last) :
    region first ∧ Reach (inside edges region) first last := by
  induction path with
  | refl => exact ⟨insideLast, Reach.refl⟩
  | @tail previous last _ edge ih =>
    have insidePrevious := closed previous last edge insideLast
    obtain ⟨insideFirst, before⟩ := ih insidePrevious
    exact ⟨insideFirst, Reach.tail before ⟨insidePrevious, insideLast, edge⟩⟩

theorem co_reaching_reach_restriction {edges : V → V → Prop} {selected : V → Prop} {first last : V}
    (path : Reach edges first last) (insideLast : ReachesSelected edges selected last) :
    ReachesSelected edges selected first ∧
      Reach (inside edges (ReachesSelected edges selected)) first last :=
  backward_closed_reach_restriction (edges := edges) (region := ReachesSelected edges selected)
    (fun _ _ edge reached => reaches_selected_predecessor edge reached) path insideLast

theorem co_reaching_selected_restriction {edges : V → V → Prop} {selected : V → Prop} {vertex : V}
    (reached : ReachesSelected edges selected vertex) :
    ReachesSelected (inside edges (ReachesSelected edges selected)) selected vertex := by
  obtain ⟨target, chosen, path⟩ := reached
  exact ⟨target, chosen, (co_reaching_reach_restriction path (reaches_selected_self chosen)).2⟩

theorem co_reaching_selected_restriction_iff (edges : V → V → Prop) (selected : V → Prop) (vertex : V) :
    ReachesSelected (inside edges (ReachesSelected edges selected)) selected vertex ↔
      ReachesSelected edges selected vertex := by
  constructor
  · intro ⟨target, chosen, path⟩
    exact ⟨target, chosen, reach_mono (fun _ _ edge => edge.2.2) path⟩
  · exact co_reaching_selected_restriction

theorem co_reaching_unselected_outside {edges : V → V → Prop} {selected : V → Prop} {vertex : V}
    (outside : ¬ ReachesSelected edges selected vertex) : ¬ selected vertex :=
  fun chosen => outside (reaches_selected_self chosen)

theorem backward_closed_pool_restriction {P : Type p} {edges : V → V → Prop} {region : V → Prop}
    (closed : ∀ first last, edges first last → region last → region first)
    {feeds : P → V → Prop} {vertex : V} (reached : PoolReached edges feeds vertex) (member : region vertex) :
    PoolReached (inside edges region) (fun pool head => feeds pool head ∧ region head) vertex := by
  obtain ⟨pool, start, feed, path⟩ := reached
  obtain ⟨insideStart, restricted⟩ := backward_closed_reach_restriction closed path member
  exact ⟨pool, start, ⟨feed, insideStart⟩, restricted⟩

theorem co_reaching_pool_restriction {P : Type p} {edges : V → V → Prop} {selected : V → Prop}
    {feeds : P → V → Prop} {vertex : V} (reached : PoolReached edges feeds vertex)
    (member : ReachesSelected edges selected vertex) :
    PoolReached (inside edges (ReachesSelected edges selected))
      (fun pool head => feeds pool head ∧ ReachesSelected edges selected head) vertex :=
  backward_closed_pool_restriction (edges := edges) (region := ReachesSelected edges selected)
    (fun _ _ edge coReached => reaches_selected_predecessor edge coReached) reached member

end ReducibleFlow.Formal

