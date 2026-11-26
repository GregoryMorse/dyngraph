module

public import Dom.Decremental.Final
public import Dom.Basic.Level
public import Dom.Inc.Update

/-! The `immDom` search and the relative sets of `dominators.py` (round D07/D08, obligation 4, lines 257-296).

`SGL-ORIG` and `SGL-MON` store dominator sets *relative to `z`* (`calcDoms(z, ∅, None)` starts the path at `z`),
and extract the new parent of an affected `w` by a cardinality search (lines 289-292): the `u` in
`allDoms = domDy[w] - {w}` with `|allDoms| = |domDy[u] ∪ domSt[u]|`.

* `rel_outside` -- the relative representation is faithful: the part of the dominator set of a vertex below `z`
  that lies outside the subtree of `z` is exactly the set of strict dominators of `z`, a constant, so the
  relative set loses nothing (`rel_inj`);
* `relCnt_eq` -- `|rel Dom(v)| = sdomCnt(v) + 1 - sdomCnt(z)`;
* `immDom_iff` -- a strict dominator `u` of `w` is its immediate dominator iff `sdomCnt w = sdomCnt u + 1`;
* `immDom_search` -- the Python test (`|allDoms| = |rel Dom(u)|` for `u` in the relative set of `w`) holds iff
  `IDom u w`, and exactly one `u` passes (`immDom_exists`).

At the fixed point the sets of the loop are `Dom(G')` (`orig_correct`, `ext_tgt`), so the search returns the
new immediate dominator, whatever the iteration order and the position of the `break`. -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r z u v w : Fin n}

/-- A strict dominator `u` of `w` is its immediate dominator iff the levels differ by one. -/
theorem immDom_iff (hu : Dom G r u w) (hne : u ≠ w) :
    sdomCnt G r w = sdomCnt G r u + 1 ↔ IDom G r u w :=
  ⟨fun h => idom_of_level hu hne h, fun h => sdomCnt_idom h⟩

/-- **Faithfulness of the relative sets.**  For `v` below `z`: a dominator of `v` lies outside the subtree of
`z` exactly when it is a strict dominator of `z`. -/
theorem rel_outside (hz : Dom G r z v) (d : Fin n) :
    (Dom G r d v ∧ ¬ Dom G r z d) ↔ (Dom G r d z ∧ d ≠ z) := by
  constructor
  · rintro ⟨h1, h2⟩
    rcases dom_total h1 hz with h | h
    · exact ⟨h, fun e => h2 (by rw [e]; exact dom_self hz.reach_left)⟩
    · exact absurd h h2
  · rintro ⟨h1, h2⟩
    exact ⟨dom_trans h1 hz, fun h3 => h2 (dom_antisymm h1 h3)⟩

/-- Two dominator sets of vertices below `z` agree iff their relative parts agree. -/
theorem rel_inj {a b : Fin n} (ha : Dom G r z a) (hb : Dom G r z b)
    (h : ∀ d, Dom G r z d → (Dom G r d a ↔ Dom G r d b)) : ∀ d, Dom G r d a ↔ Dom G r d b := by
  intro d
  by_cases hd : Dom G r z d
  · exact h d hd
  · have h1 := rel_outside ha d
    have h2 := rel_outside hb d
    constructor
    · intro x; exact (h2.mpr (h1.mp ⟨x, hd⟩)).1
    · intro x; exact (h1.mpr (h2.mp ⟨x, hd⟩)).1

open Classical in
/-- The size of the relative dominator set of `v`: the dominators of `v` that `z` dominates. -/
@[expose] noncomputable def relCnt (G : Graph n) (r z v : Fin n) : Nat :=
  (List.finRange n).countP (fun d => decide (Dom G r d v ∧ Dom G r z d))

open Classical in
theorem cnt_split (l : List (Fin n)) (P Q : Fin n → Prop) :
    l.countP (fun d => decide (P d)) =
      l.countP (fun d => decide (P d ∧ Q d)) + l.countP (fun d => decide (P d ∧ ¬ Q d)) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons, ih]
    by_cases hp : P a <;> by_cases hq : Q a <;> simp [hp, hq] <;> omega

open Classical in
/-- **The relative count.**  `|rel Dom(v)| + sdomCnt(z) = sdomCnt(v) + 1` for `v` below `z`. -/
theorem relCnt_eq (hz : Dom G r z v) : relCnt G r z v + sdomCnt G r z = sdomCnt G r v + 1 := by
  unfold relCnt sdomCnt
  have h1 := countP_step (fun e => Dom G r e v) (fun e => Dom G r e v ∧ e ≠ v) v
    (fun e => by
      constructor
      · intro h
        by_cases he : e = v
        · exact Or.inl he
        · exact Or.inr ⟨h, he⟩
      · rintro (rfl | h)
        · exact dom_self hz.reach
        · exact h.1) (fun h => h.2 rfl) (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
  have h2 := cnt_split (List.finRange n) (fun e => Dom G r e v) (fun e => Dom G r z e)
  have h3 : (List.finRange n).countP (fun d => decide (Dom G r d v ∧ ¬ Dom G r z d)) =
      (List.finRange n).countP (fun d => decide (Dom G r d z ∧ d ≠ z)) := by
    apply List.countP_congr
    intro d _
    simp only [decide_eq_true_eq]
    exact ⟨fun h => (rel_outside hz d).mp h, fun h => (rel_outside hz d).mpr h⟩
  omega

/-- **The `immDom` search of lines 289-292.**  For `u` in the relative set of `w` (`u ≠ w`, `u` dominates `w`,
`z` dominates `u`), the Python test `|allDoms| = |rel Dom(u)|`, with `|allDoms| = |rel Dom(w)| - 1`, holds iff
`u` is the immediate dominator of `w`. -/
theorem immDom_search (hzw : Dom G r z w) (hu : Dom G r u w) (hzu : Dom G r z u) (hne : u ≠ w) :
    relCnt G r z w = relCnt G r z u + 1 ↔ IDom G r u w := by
  have h1 := relCnt_eq hzw
  have h2 := relCnt_eq hzu
  rw [← immDom_iff hu hne]
  omega

/-- The search always succeeds, and the vertex it finds is unique. -/
theorem immDom_exists (hzw : Dom G r z w) (hwz : w ≠ z) :
    ∃ u, (u ≠ w ∧ Dom G r u w ∧ Dom G r z u ∧ relCnt G r z w = relCnt G r z u + 1) ∧
      ∀ u', (u' ≠ w ∧ Dom G r u' w ∧ Dom G r z u' ∧ relCnt G r z w = relCnt G r z u' + 1) → u' = u := by
  have hwr : w ≠ r := by
    intro e
    subst e
    exact hwz (dom_root_eq hzw).symm
  obtain ⟨u, hu⟩ := idom_exists hzw.reach hwr
  have hzu : Dom G r z u := hu.2.2 z (Ne.symm hwz) hzw
  refine ⟨u, ⟨hu.1, hu.2.1, hzu, (immDom_search hzw hu.2.1 hzu hu.1).mpr hu⟩, ?_⟩
  rintro u' ⟨hne', hd', hzu', hc'⟩
  exact idom_unique ((immDom_search hzw hd' hzu' hne').mp hc') hu

end

end Dom
