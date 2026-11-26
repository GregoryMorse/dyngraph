module
public import GeneralPooledReachableFamilies

@[expose] public section

/-! Both full graph-and-feed inverses for the actual pooled reachable set.
Empty selected sets are included; feed bits outside the set are absent. -/
namespace ReducibleFlow.Formal

universe p u
variable {P : Type p} {V : Type u}

noncomputable def generalPooledReachableJoinEdges {selected : V → Prop}
    (data : GeneralPooledReachableData P selected) (a b : V) : Prop := by
  classical
  exact if inFirst : selected a then
    if inLast : selected b then data.fst.val.fst.val ⟨a, inFirst⟩ ⟨b, inLast⟩ else False
  else if different : a ≠ b then data.snd ⟨(a, b), inFirst, different⟩ else False

noncomputable def generalPooledReachableJoinFeeds {selected : V → Prop}
    (data : GeneralPooledReachableData P selected) (pool : P) (v : V) : Prop := by
  classical
  exact if inside : selected v then data.fst.val.snd pool ⟨v, inside⟩ else False

theorem general_pooled_reachable_join_loopless {selected : V → Prop}
    (data : GeneralPooledReachableData P selected) : Loopless (generalPooledReachableJoinEdges data) := by
  classical
  intro v
  unfold generalPooledReachableJoinEdges
  by_cases inside : selected v
  · rw [dite_eq_left inside, dite_eq_left inside]
    exact data.fst.val.fst.property ⟨v, inside⟩
  · rw [dite_eq_right inside, dite_eq_right (fun different => different rfl)]
    exact False.elim

theorem general_pooled_reachable_join_exact {selected : V → Prop}
    (data : GeneralPooledReachableData P selected) (v : V) :
    PoolReached (generalPooledReachableJoinEdges data) (generalPooledReachableJoinFeeds data) v ↔ selected v := by
  classical
  have closed : ∀ a b, generalPooledReachableJoinEdges data a b → selected a → selected b := by
    intro a b edge inFirst
    unfold generalPooledReachableJoinEdges at edge
    rw [dite_eq_left inFirst] at edge
    by_cases inLast : selected b
    · exact inLast
    · rw [dite_eq_right inLast] at edge
      exact False.elim edge
  constructor
  · intro ⟨pool, start, feed, path⟩
    have startInside : selected start := by
      by_cases inside : selected start
      · exact inside
      · unfold generalPooledReachableJoinFeeds at feed
        rw [dite_eq_right inside] at feed
        exact False.elim feed
    induction path with
    | refl => exact startInside
    | tail _ edge ih => exact closed _ _ edge ih
  · intro inside
    obtain ⟨pool, start, feed, path⟩ := data.fst.property ⟨v, inside⟩
    refine ⟨pool, start.val, ?_, ?_⟩
    · unfold generalPooledReachableJoinFeeds
      rw [dite_eq_left start.property]
      exact feed
    · exact reach_map Subtype.val (fun first last edge => by
        unfold generalPooledReachableJoinEdges
        rw [dite_eq_left first.property, dite_eq_left last.property]
        exact edge) path

noncomputable def generalPooledReachableJoin {selected : V → Prop}
    (data : GeneralPooledReachableData P selected) : GeneralPooledReachableFiber P selected :=
  ⟨(⟨generalPooledReachableJoinEdges data, general_pooled_reachable_join_loopless data⟩,
      generalPooledReachableJoinFeeds data), general_pooled_reachable_join_exact data⟩

def generalPooledReachableSplit {selected : V → Prop}
    (graph : GeneralPooledReachableFiber P selected) : GeneralPooledReachableData P selected := by
  have internalReach : ∀ v : {v : V // selected v},
      PoolReached (inducedRelation graph.val.fst.val selected)
        (fun pool v => graph.val.snd pool v.val) v := by
    intro v
    obtain ⟨pool, start, feed, path⟩ := (graph.property v.val).mpr v.property
    have startInside := (graph.property start).mp (pool_reached_feed feed)
    have lift : ∀ {last : V}, Reach graph.val.fst.val start last → ∀ inside : selected last,
        Reach (inducedRelation graph.val.fst.val selected) ⟨start, startInside⟩ ⟨last, inside⟩ := by
      intro last walk
      induction walk with
      | refl => intro inside; exact Reach.refl
      | @tail previous last before edge ih =>
        intro inside
        exact Reach.tail (ih ((graph.property previous).mp ⟨pool, start, feed, before⟩)) edge
    exact ⟨pool, ⟨start, startInside⟩, feed, lift path v.property⟩
  exact (⟨(⟨inducedRelation graph.val.fst.val selected, fun v => graph.val.fst.property v.val⟩,
      fun pool v => graph.val.snd pool v.val), internalReach⟩,
    fun pair => graph.val.fst.val pair.val.fst pair.val.snd)

theorem general_pooled_reachable_join_split {selected : V → Prop}
    (graph : GeneralPooledReachableFiber P selected) :
    generalPooledReachableJoin (generalPooledReachableSplit graph) = graph := by
  classical
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    funext a b
    change (if inFirst : selected a then
      if inLast : selected b then graph.val.fst.val a b else False
      else if different : a ≠ b then graph.val.fst.val a b else False) = graph.val.fst.val a b
    by_cases inFirst : selected a
    · rw [dite_eq_left inFirst]
      by_cases inLast : selected b
      · rw [dite_eq_left inLast]
      · rw [dite_eq_right inLast]
        apply propext
        exact ⟨False.elim, fun edge => inLast ((graph.property b).mp
          (pool_reached_step ((graph.property a).mpr inFirst) edge))⟩
    · rw [dite_eq_right inFirst]
      by_cases different : a ≠ b
      · rw [dite_eq_left different]
      · rw [dite_eq_right different]
        apply propext
        exact ⟨False.elim, fun edge => graph.val.fst.property a
          ((Classical.byContradiction different).symm ▸ edge)⟩
  · funext pool v
    change (if inside : selected v then graph.val.snd pool v else False) = graph.val.snd pool v
    by_cases inside : selected v
    · rw [dite_eq_left inside]
    · rw [dite_eq_right inside]
      apply propext
      exact ⟨False.elim, fun feed => inside ((graph.property v).mp (pool_reached_feed feed))⟩

theorem general_pooled_reachable_split_join {selected : V → Prop}
    (data : GeneralPooledReachableData P selected) :
    generalPooledReachableSplit (generalPooledReachableJoin data) = data := by
  classical
  apply Prod.ext
  · apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      funext a b
      change generalPooledReachableJoinEdges data a.val b.val = data.fst.val.fst.val a b
      unfold generalPooledReachableJoinEdges
      rw [dite_eq_left a.property, dite_eq_left b.property]
    · funext pool v
      change generalPooledReachableJoinFeeds data pool v.val = data.fst.val.snd pool v
      unfold generalPooledReachableJoinFeeds
      rw [dite_eq_left v.property]
  · funext pair
    change generalPooledReachableJoinEdges data pair.val.fst pair.val.snd = data.snd pair
    unfold generalPooledReachableJoinEdges
    rw [dite_eq_right pair.property.1, dite_eq_left pair.property.2]
    cases pair with
    | mk pair valid => cases pair; rfl

end ReducibleFlow.Formal

