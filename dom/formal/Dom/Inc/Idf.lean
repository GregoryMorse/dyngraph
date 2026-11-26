module

public import Dom.Insert.Semantic
public import Dom.Basic.Level

/-! The affected set of an insertion is `({y} ∪ IDF(y))` above level `level(z)+1` (round D03).

`DFr a w` is the dominance frontier relation: `a` dominates a reachable predecessor of `w` but does not
strictly dominate `w`.  `Idf G r y` is `{y} ∪ IDF({y})`, the closure of `{y}` under `DFr`.

* `affected_iff_idf` -- for `z` a nearest common dominator of `x` and `y`:
    `Affected G r x y w ↔ Idf G r y w ∧ level z + 1 < level w`,
  where `Affected` (from `Insert/Semantic.lean`) is "the immediate dominator of `w` is lost by inserting
  `(x, y)`".  Together with `ins_idom_lost`/`ins_idom_kept` this is the semantic correctness of the
  `domAffected` set of `do_inc_dom_sreedhar_gao_lee`.
* `level_le_df` -- the frontier never goes deeper: `w ∈ DF(a)` implies `level w ≤ level a`.

Auxiliary walk lemmas: `PthL.inside` (a walk avoiding `u` that ends below `u` stays below `u`) and
`walk_in_sub` (a dominator reaches what it dominates inside its own subtree). -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z u w d e a p b v : Fin n}

/-- `w` is in the dominance frontier of `a`: `a` dominates a predecessor of `w` without strictly
dominating `w`. -/
@[expose] def DFr (G : Graph n) (r a w : Fin n) : Prop :=
  ∃ p, G p w ∧ Reach G r p ∧ Dom G r a p ∧ ¬ (Dom G r a w ∧ a ≠ w)

/-- `{y} ∪ IDF({y})`: the closure of `{y}` under the dominance frontier. -/
inductive Idf (G : Graph n) (r y : Fin n) : Fin n → Prop
  | base : Idf G r y y
  | step {a w : Fin n} : Idf G r y a → DFr G r a w → Idf G r y w

open Classical in
theorem sdomCnt_mono (h : ∀ d, (Dom G r d w ∧ d ≠ w) → (Dom G r d a ∧ d ≠ a)) :
    sdomCnt G r w ≤ sdomCnt G r a := by
  unfold sdomCnt
  apply List.countP_mono_left
  intro d _ hd
  simp only [decide_eq_true_eq] at hd ⊢
  exact h d hd

/-- **The frontier never goes deeper.** -/
theorem level_le_df (h : DFr G r a w) : sdomCnt G r w ≤ sdomCnt G r a := by
  obtain ⟨p, ep, hp, hap, hn⟩ := h
  by_cases haw : a = w
  · subst haw; exact Nat.le_refl _
  have hnd : ¬ Dom G r a w := fun h' => hn ⟨h', haw⟩
  apply sdomCnt_mono
  intro d ⟨hdw, hdw'⟩
  have hdp : Dom G r d p := entry hdw (Ne.symm hdw') ep hp
  have hda : Dom G r d a := by
    rcases dom_total hdp hap with h | h
    · exact h
    · exact absurd (dom_trans h hdw) hnd
  refine ⟨hda, fun hh => ?_⟩
  subst hh
  exact hnd hdw

theorem Reach.of_edge (hp : Reach G r p) (e : G p w) : Reach G r w := by
  obtain ⟨k, q⟩ := hp
  exact ⟨k + 1, PthL.step q e trivial⟩

theorem eq_of_dom_root (h : Dom G r d r) : d = r := by
  apply Classical.byContradiction
  intro hne
  exact h.2 ⟨0, PthL.refl (Ne.symm hne)⟩

open Classical in
theorem sdomCnt_root (G : Graph n) (r : Fin n) : sdomCnt G r r = 0 := by
  unfold sdomCnt
  apply List.countP_eq_zero.mpr
  intro d _
  simp only [decide_eq_true_eq]
  exact fun ⟨h1, h2⟩ => h2 (eq_of_dom_root h1)

theorem lvl_dom_le (h : Dom G r u z) : sdomCnt G r u ≤ sdomCnt G r z := by
  by_cases e : u = z
  · subst e; exact Nat.le_refl _
  · exact Nat.le_of_lt (sdomCnt_lt h e)

/-- A walk avoiding `u` from a reachable vertex to a vertex below `u` stays below `u`. -/
theorem PthL.inside (hr : Reach G r y) {k : Nat} (q : PthL G (fun t => t ≠ u) y w k) :
    Dom G r u w → PthL G (fun t => t ≠ u ∧ Dom G r u t) y w k := by
  induction q with
  | refl s => intro h; exact PthL.refl ⟨s, h⟩
  | step q' e s ih =>
    rename_i v0 w0 k0
    intro h
    have hv0 : Reach G r v0 := by
      obtain ⟨k1, p1⟩ := hr
      exact ⟨k1 + k0, p1.append (q'.mono fun _ _ => trivial)⟩
    exact PthL.step (ih (entry h s e hv0)) e ⟨s, h⟩

/-- A dominator reaches what it dominates by a walk inside its own subtree. -/
theorem walk_in_sub (hap : Dom G r a p) : ∃ k, PthL G (fun t => Dom G r a t) a p k := by
  obtain ⟨k, R⟩ := hap.1
  have har : Reach G r a := hap.reach_left
  rcases R.split_last a with q | ⟨k1, k2, _, _, tl⟩
  · exact absurd ⟨_, q.mono fun _ h => h.2⟩ hap.2
  · rcases tl with ⟨hv, _⟩ | ⟨b', k2', _, eb, q⟩
    · subst hv
      exact ⟨0, PthL.refl (dom_self har)⟩
    · have hb' : Reach G r b' := by
        obtain ⟨kk, pk⟩ := har
        exact ⟨kk + 1, PthL.step pk eb trivial⟩
      have q' : PthL G (fun t => t ≠ a) b' p k2' := q.mono fun _ h => h.2
      have qi := q'.inside hb' hap
      have hb'dom : Dom G r a b' := qi.src.2
      exact ⟨1 + k2', (PthL.edge eb (dom_self har) hb'dom).append (qi.mono fun _ h => h.2)⟩

/-- Along a walk below `u`, some element of `{y} ∪ IDF(y)` dominates the current vertex and lies strictly
below `u`. -/
theorem idf_walk (hy : Reach G r y) {k : Nat} (q : PthL G (fun t => t ≠ u ∧ Dom G r u t) y v k) :
    ∃ a, Idf G r y a ∧ Dom G r a v ∧ a ≠ u ∧ Dom G r u a := by
  induction q with
  | refl s => exact ⟨_, Idf.base, dom_self hy, s.1, s.2⟩
  | step q' e s ih =>
    rename_i v0 w0 k0
    obtain ⟨a, hIa, hav, hau, hua⟩ := ih
    by_cases hd : Dom G r a w0
    · exact ⟨a, hIa, hd, hau, hua⟩
    · exact ⟨w0, Idf.step hIa ⟨v0, e, hav.reach, hav, fun h => hd h.1⟩, dom_self s.2.reach, s.1, s.2⟩

/-- An immediate dominator avoided by a walk from `y` puts `w` into `{y} ∪ IDF(y)`. -/
theorem idf_of_walk (hy : Reach G r y) (hu : IDom G r u w) (h : AvP G u y w) : Idf G r y w := by
  obtain ⟨k, q⟩ := h
  have qi := q.inside hy hu.2.1
  cases qi with
  | refl s => exact Idf.base
  | step q' e s =>
    obtain ⟨a, hIa, hav, hau, hua⟩ := idf_walk hy q'
    refine Idf.step hIa ⟨_, e, hav.reach, hav, fun ⟨haw, hne⟩ => hau ?_⟩
    exact dom_antisymm (hu.2.2 a hne haw) hua

/-- If the immediate dominator of `w` is lost, `w` lies deep enough. -/
theorem level_of_affected (hz : IsNca G r x y z) (hy : Reach G r y) (h : Affected G r x y w) :
    sdomCnt G r z + 1 < sdomCnt G r w := by
  obtain ⟨u, hu, hnx, hav⟩ := h
  have duy : Dom G r u y := dom_of_avp hu.2.1 hy hav
  have dzu : Dom G r z u := by
    rcases dom_total hz.2.1 duy with h | h
    · exact h
    · exact absurd (dom_trans h hz.1) hnx
  have nzu : z ≠ u := fun h => hnx (h ▸ hz.1)
  have := sdomCnt_lt dzu nzu
  have := sdomCnt_idom hu
  omega

/-- Every element of `{y} ∪ IDF(y)` at level above `level z + 1` is affected. -/
theorem affected_of_idf (hx : Reach G r x) (hy : Reach G r y) (hz : IsNca G r x y z)
    (h : Idf G r y w) : sdomCnt G r z + 1 < sdomCnt G r w → Affected G r x y w := by
  induction h with
  | base =>
    intro hlev
    have hyr : y ≠ r := by
      intro h0
      subst h0
      rw [sdomCnt_root] at hlev
      omega
    obtain ⟨u, hu⟩ := idom_exists hy hyr
    refine ⟨u, hu, fun hux => ?_, 0, PthL.refl (Ne.symm hu.1)⟩
    have duz : Dom G r u z := hz.2.2 u hux (hu.2.1)
    have := lvl_dom_le duz
    have := sdomCnt_idom hu
    omega
  | @step a0 w0 hIa hdf ih =>
    intro hlev
    have hle := level_le_df hdf
    have iha := ih (by omega)
    by_cases haw : a0 = w0
    · subst haw; exact iha
    obtain ⟨p, ep, hp, hap, hn⟩ := hdf
    have hnd : ¬ Dom G r a0 w0 := fun h' => hn ⟨h', haw⟩
    have hw0 : w0 ≠ r := by
      intro h0
      subst h0
      rw [sdomCnt_root] at hlev
      omega
    obtain ⟨u', hu'⟩ := idom_exists (Reach.of_edge hp ep) hw0
    have hu'p : Dom G r u' p := entry hu'.2.1 (Ne.symm hu'.1) ep hp
    have hu'a : Dom G r u' a0 := by
      rcases dom_total hu'p hap with h | h
      · exact h
      · exact absurd (dom_trans h hu'.2.1) hnd
    have hne : u' ≠ a0 := fun h => hnd (h ▸ hu'.2.1)
    obtain ⟨ua, hua, huanx, hav⟩ := iha
    have hu'ua : Dom G r u' ua := hua.2.2 u' hne hu'a
    have hav' : AvP G u' y a0 := by
      by_cases e : u' = ua
      · subst e; exact hav
      · exact avp_up hu'ua e hua.2.1 hav
    obtain ⟨k2, W⟩ := walk_in_sub hap
    have W' : PthL G (fun t => t ≠ u') a0 p k2 :=
      W.mono fun t ht h => hne (dom_antisymm (h ▸ ht) hu'a).symm
    obtain ⟨k1, V⟩ := hav'
    have full : AvP G u' y w0 := ⟨_, PthL.step (V.append W') ep (Ne.symm hu'.1)⟩
    refine ⟨u', hu', fun hux => ?_, full⟩
    have duy : Dom G r u' y := dom_of_avp hu'.2.1 hy full
    have duz : Dom G r u' z := hz.2.2 u' hux duy
    have := lvl_dom_le duz
    have := sdomCnt_idom hu'
    omega

/-- **The affected set of an insertion is `({y} ∪ IDF(y))` above level `level z + 1`.** -/
theorem affected_iff_idf (hx : Reach G r x) (hy : Reach G r y) (hz : IsNca G r x y z) :
    Affected G r x y w ↔ (Idf G r y w ∧ sdomCnt G r z + 1 < sdomCnt G r w) := by
  constructor
  · intro h
    obtain ⟨u, hu, _, hav⟩ := id h
    exact ⟨idf_of_walk hy hu hav, level_of_affected hz hy h⟩
  · intro ⟨h1, h2⟩
    exact affected_of_idf hx hy hz h1 h2

end

end Dom
