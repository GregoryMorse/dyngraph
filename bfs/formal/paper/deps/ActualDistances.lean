module
public import Metric
public import ParentState

@[expose] public section

/-! Actual shortest-path distances on the reachable output, with no
distance-certificate assumption and no requirement that every registered
vertex is reachable. The construction is obtained from the proved replay.
Only the meaningful values on reachable vertices are specified. -/
namespace DynamicLexBFS.ActualDistances
open Completion Relabel Metric
variable {α : Type} [DecidableEq α]

def ShortestOn (E : α → α → Bool) (r : α) (order : List α) (d : α → Nat) : Prop :=
  ∀ v ∈ order, Walk E r v (d v) ∧ ∀ k, Walk E r v k → d v ≤ k

theorem position_index (order : List α) (r : α) (hn : order.Nodup)
    (i : Nat) (hi : i < order.length) : order.idxOf (position order r i) = i := by
  rw [position_eq order r i hi]
  exact hn.idxOf_getElem i hi

/-- The level-monotonicity and earliest-parent assertions of lem:levels,
stated on the original graph and its actual vertex labels. -/
theorem rooted_distances (E : α → α → Bool) (r : α) (V order : List α)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order) :
    ∃ d : α → Nat, d r = 0 ∧ ShortestOn E r order d ∧
      (∀ i j, i ≤ j → j < order.length → d (position order r i) ≤ d (position order r j)) ∧
      (∀ v ∈ order, v ≠ r → ∃ u,
        ParentState.first E r order v = some u ∧ d v = d u + 1) := by
  obtain ⟨p, level, hp, hl, hm, hs⟩ := rooted_order_bfs E r V order hr hn ho
  let d : α → Nat := fun v => level (order.idxOf v)
  have hd : ∀ i, i < order.length → d (position order r i) = level i := by
    intro i hi
    exact congrArg level (position_index order r ho.2.1 i hi)
  have hzero : 0 < order.length := by
    have hne : order ≠ [] := by intro he; have hh := ho.1; simp [he] at hh
    exact List.length_pos_iff.mpr hne
  refine ⟨d, ?_, ?_, ?_, ?_⟩
  · have h0 := hd 0 hzero
    rw [Metric.root_position E r V order ho] at h0
    exact h0.trans hl.1
  · intro v hv
    obtain ⟨i, hi, hiv⟩ := position_exists order r v hv
    have hdv : d v = level i := by rw [← hiv]; exact hd i hi
    refine ⟨?_, ?_⟩
    · rw [hdv, ← hiv]
      exact walk_lower E r V order ho (hs i hi).1
    · intro k hw
      obtain ⟨j, hj, hjv, hjw⟩ := walk_lift E r V order ho hw
      have hji : j = i := (List.Nodup.getD_inj hj hi ho.2.1).mp (hjv.trans hiv.symm)
      subst j
      rw [hdv]
      exact (hs i hi).2 k hjw
  · intro i j hij hj
    rw [hd i (by omega), hd j hj]
    exact hm i j hij hj
  · intro v hv hvr
    obtain ⟨i, hi, hiv⟩ := position_exists order r v hv
    have hi0 : 0 < i := by
      by_cases he : i = 0
      · subst i
        exact False.elim (hvr (hiv.symm.trans (Metric.root_position E r V order ho)))
      · omega
    have hpi := (hp i hi0 hi).1
    refine ⟨position order r (p i), ?_, ?_⟩
    · rw [← hiv]
      exact ParentState.first_agrees_with_earliest E r V order ho p hp i hi0 hi
    · rw [← hiv, hd i hi, hd (p i) (by omega)]
      exact hl.2 i hi0 hi

omit [DecidableEq α] in
theorem shortest_unique (E : α → α → Bool) (r : α) (order : List α) (a b : α → Nat)
    (ha : ShortestOn E r order a) (hb : ShortestOn E r order b) :
    ∀ v ∈ order, a v = b v := by
  intro v hv
  exact Nat.le_antisymm ((ha v hv).2 _ (hb v hv).1) ((hb v hv).2 _ (ha v hv).1)

/-- The same conclusions hold for any definition of graph distance with
the usual shortest-walk meaning, rather than for a particular encoding. -/
theorem distance_monotone (E : α → α → Bool) (r : α) (V order : List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order)
    (hd : ShortestOn E r order d) :
    ∀ i j, i ≤ j → j < order.length → d (position order r i) ≤ d (position order r j) := by
  obtain ⟨d', _, hs, hm, _⟩ := rooted_distances E r V order hr hn ho
  have he := shortest_unique E r order d d' hd hs
  intro i j hij hj
  rw [he _ (position_mem order r i (by omega)), he _ (position_mem order r j hj)]
  exact hm i j hij hj

theorem level_block (E : α → α → Bool) (r : α) (V order : List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order)
    (hd : ShortestOn E r order d) (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k)
    (hk : k < order.length) (he : d (position order r i) = d (position order r k)) :
    d (position order r j) = d (position order r i) := by
  have hm := distance_monotone E r V order d hr hn ho hd
  have h₁ := hm i j hij (by omega)
  have h₂ := hm j k hjk hk
  omega

theorem parent_distance (E : α → α → Bool) (r : α) (V order : List α) (d : α → Nat)
    (hr : r ∈ V) (hn : V.Nodup) (ho : RootedOrder E r V order)
    (hd : ShortestOn E r order d) (v : α) (hv : v ∈ order) (hvr : v ≠ r) :
    ∃ u, ParentState.first E r order v = some u ∧ d v = d u + 1 := by
  obtain ⟨d', _, hs, _, hp⟩ := rooted_distances E r V order hr hn ho
  obtain ⟨u, hu, hud⟩ := hp v hv hvr
  have hum : u ∈ order := by
    have hf : order.find? (fun p => E p v) = some u := by
      simpa only [ParentState.first, ite_eq_right hvr] using hu
    exact List.mem_of_find?_eq_some hf
  have he := shortest_unique E r order d d' hd hs
  exact ⟨u, hu, by rw [he v hv, he u hum]; exact hud⟩

end DynamicLexBFS.ActualDistances
