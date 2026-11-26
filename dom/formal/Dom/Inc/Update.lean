module

public import Dom.Inc.PiggyBankRun

/-! The incremental update is correct (round D05, part 3): `SGL-INC`.

Inserting an edge `(x, y)` between reachable vertices, with `z` a nearest common dominator of `x` and `y`,
the algorithm `do_inc_dom_sreedhar_gao_lee`

1. computes `A = ({y} ∪ IDF(y)) ∩ {level > level(z)+1}` with `compute_idf`
   (`compute_idf_correct`: the piggy-bank loop returns `IDF({y})`, in at most `3 n` steps and with
   linear work),
2. re-parents every `w ∈ A` to `z` (`treeUpd`), and
3. updates the J-edges (`jUpd`): add `(x, y)` unless it became a tree edge, and every edge `(u, w)` from the
   old parent `u` of an affected `w`.

`inc_correct` shows the result is exactly the immediate-dominator relation `IDom (G.ins x y) r` and the
J-edge relation `JEdge (G.ins x y) r`.  `dom_ins_dead` handles an inserted edge with an unreachable source
(nothing changes; the algorithm returns early). -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z u w c p d v : Fin n}

theorem idf_reach (hy : Reach G r y) (h : Idf G r y w) : Reach G r w := by
  induction h with
  | base => exact hy
  | step _ hdf _ =>
    obtain ⟨p, ep, hp, _⟩ := hdf
    exact Reach.of_edge hp ep

/-- The abstract piggy-bank frontier over the dominator tree equals the semantic closure. -/
theorem idfA_iff_idf (hy : Reach G r y) :
    PB.IdfA (IDom G r) (JEdge G r) (sdomCnt G r) y w ↔ Idf G r y w := by
  constructor
  · intro h
    induction h with
    | base => exact Idf.base
    | @step a w0 hIa hdf ih =>
      obtain ⟨t, hsub, hj, hl⟩ := hdf
      have hra := idf_reach hy ih
      have hat := dom_of_sub hra hsub
      exact Idf.step ih (dfj_iff_dfr.mp ⟨t, hj, hat, hl⟩)
  · intro h
    induction h with
    | base => exact PB.IdfA.base
    | @step a w0 hIa hdf ih =>
      obtain ⟨t, hj, hat, hl⟩ := dfj_iff_dfr.mpr hdf
      exact PB.IdfA.step ih ⟨t, sub_of_dom hat, hj, hl⟩

/-- The J-edge relation with the extra edge `(x, y)` present when `c` holds: the algorithm adds `(x, y)`
to `jsucc` *before* calling `compute_idf`. -/
@[expose] def JPlus (J : Fin n → Fin n → Prop) (x y : Fin n) (c : Prop) : Fin n → Fin n → Prop :=
  fun p w => J p w ∨ (c ∧ p = x ∧ w = y)

/-- An extra J-edge into the start vertex `y` is harmless: `y` is in the closure anyway. -/
theorem idfA_plus (J : Fin n → Fin n → Prop) (c : Prop) (lv : Fin n → Nat) :
    PB.IdfA (IDom G r) (JPlus J x y c) lv y w ↔ PB.IdfA (IDom G r) J lv y w := by
  constructor
  · intro h
    induction h with
    | base => exact PB.IdfA.base
    | @step a w0 hIa hdf ih =>
      obtain ⟨t, hsub, hj, hl⟩ := hdf
      rcases hj with hj | ⟨_, _, hw⟩
      · exact PB.IdfA.step ih ⟨t, hsub, hj, hl⟩
      · subst hw; exact PB.IdfA.base
  · intro h
    induction h with
    | base => exact PB.IdfA.base
    | @step a w0 hIa hdf ih =>
      obtain ⟨t, hsub, hj, hl⟩ := hdf
      exact PB.IdfA.step ih ⟨t, hsub, Or.inl hj, hl⟩

/-- **`compute_idf` on the dominator DJ graph.**  Some run from the initial state terminates in at most
`3 n` steps, its result set `idf ∪ {y}` is exactly `{y} ∪ IDF(y)`, and its work is at most
`Σ_t 2 (1 + wt t)`.  The run is over the J-edges *including* the new edge `(x, y)` (when `c`). -/
theorem compute_idf_correct (hy : Reach G r y) (c : Prop) (wt : Fin n → Nat) :
    ∃ k s, PB.Run (IDom G r) (JPlus (JEdge G r) x y c) (sdomCnt G r) y
        (PB.init (sdomCnt G r y) y) s k ∧
      k ≤ 3 * n ∧ (∀ w, Idf G r y w ↔ (w = y ∨ s.idf w)) ∧
      PB.work wt s ≤ PB.workBound wt := by
  obtain ⟨k, s, rn, hk, _, hfin, hw⟩ :=
    PB.compute_idf_spec (Ch := IDom G r) (Jx := JPlus (JEdge G r) x y c) (lv := sdomCnt G r)
      (y := y) wt
  refine ⟨k, s, rn, hk, fun w => ?_, hw⟩
  rw [← hfin w, idfA_plus]
  exact (idfA_iff_idf hy).symm

/-- The affected set of the insertion: `{y} ∪ IDF(y)` above level `level z + 1`. -/
@[expose] def AffSet (G : Graph n) (r y z w : Fin n) : Prop :=
  Idf G r y w ∧ sdomCnt G r z + 1 < sdomCnt G r w

theorem idom_root_false (h : IDom G r c r) : False :=
  h.1 (eq_of_dom_root h.2.1)

theorem idom_of_level (hd : Dom G r d v) (hne : d ≠ v) (hl : sdomCnt G r v = sdomCnt G r d + 1) :
    IDom G r d v := by
  have hvr : v ≠ r := by
    intro h0
    subst h0
    exact hne (eq_of_dom_root hd)
  obtain ⟨e, he⟩ := idom_exists hd.reach hvr
  have hde : Dom G r d e := he.2.2 d hne hd
  have hlev := sdomCnt_idom he
  by_cases hed : d = e
  · subst hed; exact he
  · have := sdomCnt_lt hde hed
    omega

/-- **The immediate-dominator relation after the insertion.**  Affected vertices hang from `z`; all others
keep their immediate dominator. -/
theorem idom_ins_iff (hx : Reach G r x) (hy : Reach G r y) (hz : IsNca G r x y z) (c w : Fin n) :
    IDom (G.ins x y) r c w ↔
      (AffSet G r y z w ∧ c = z) ∨ (¬ AffSet G r y z w ∧ IDom G r c w) := by
  have aff := affected_iff_idf hx hy hz (w := w)
  constructor
  · intro h
    have hr : Reach G r w := (reach_ins_iff (x := x) hy).mp h.2.1.1
    have hwr : w ≠ r := by
      intro e
      subst e
      exact h.1 (eq_of_dom_root h.2.1)
    obtain ⟨u, hu⟩ := idom_exists hr hwr
    by_cases hA : Affected G r x y w
    · obtain ⟨u', hu', hl, ha⟩ := hA
      have := ins_idom_lost hx hy hz hu' hl ha
      exact Or.inl ⟨aff.mp ⟨u', hu', hl, ha⟩, idom_unique h this⟩
    · refine Or.inr ⟨fun h' => hA (aff.mpr h'), ?_⟩
      have hk : ¬ (¬ Dom G r u x ∧ AvP G u y w) := fun hh => hA ⟨u, hu, hh.1, hh.2⟩
      have := ins_idom_kept hx hy hu hk
      rw [idom_unique h this]
      exact hu
  · rintro (⟨hA, hc⟩ | ⟨hA, hc⟩)
    · subst hc
      obtain ⟨u, hu, hl, ha⟩ := aff.mpr hA
      exact ins_idom_lost hx hy hz hu hl ha
    · have hnaff : ¬ Affected G r x y w := fun h' => hA (aff.mp h')
      have hk : ¬ (¬ Dom G r c x ∧ AvP G c y w) := fun hh => hnaff ⟨c, hc, hh.1, hh.2⟩
      exact ins_idom_kept hx hy hc hk

/-- No edge leaves `z` into an affected vertex (so the new tree edge `(z, w)` was never a J-edge). -/
theorem no_edge_z (hx : Reach G r x) (hy : Reach G r y) (hz : IsNca G r x y z)
    (hA : AffSet G r y z w) : ¬ G z w := by
  intro e
  obtain ⟨u, hu, hl, ha⟩ := (affected_iff_idf hx hy hz).mpr hA
  have duy : Dom G r u y := dom_of_avp hu.2.1 hy ha
  have dzu : Dom G r z u := by
    rcases dom_total hz.2.1 duy with h | h
    · exact h
    · exact absurd (dom_trans h hz.1) hl
  have hzr : Reach G r z := hz.1.reach_left
  have dz : Dom G r u z := entry hu.2.1 (Ne.symm hu.1) e hzr
  have hzu : z = u := dom_antisymm dzu dz
  apply hl
  rw [← hzu]
  exact hz.1

/-- **The J-edge relation after the insertion** (`jsucc` of `do_inc_dom_sreedhar_gao_lee`): the old J-edges,
the new edge `(x, y)` unless it is a tree edge (`z ≠ x`, or a self-loop), and the edges from the old parent of
an affected vertex into it. -/
theorem inc_jedge (hx : Reach G r x) (hy : Reach G r y) (hz : IsNca G r x y z) (p w : Fin n) :
    JEdge (G.ins x y) r p w ↔
      JEdge G r p w ∨ (p = x ∧ w = y ∧ (z ≠ x ∨ x = y)) ∨
        (AffSet G r y z w ∧ IDom G r p w ∧ (G.ins x y) p w) := by
  have hid := idom_ins_iff hx hy hz p w
  have hreach : Reach (G.ins x y) r p ↔ Reach G r p := reach_ins_iff (x := x) hy
  constructor
  · rintro ⟨e, hp, hn⟩
    have hp0 : Reach G r p := hreach.mp hp
    rcases e with e | ⟨hpx, hwy⟩
    · by_cases hi : IDom G r p w
      · by_cases hA : AffSet G r y z w
        · exact Or.inr (Or.inr ⟨hA, hi, Or.inl e⟩)
        · exact absurd (hid.mpr (Or.inr ⟨hA, hi⟩)) hn
      · exact Or.inl ⟨e, hp0, hi⟩
    · subst hpx
      subst hwy
      by_cases hc : z ≠ p ∨ p = w
      · exact Or.inr (Or.inl ⟨rfl, rfl, hc⟩)
      · exfalso
        have hzx : z = p := Classical.byContradiction fun h => hc (Or.inl h)
        have hxy : p ≠ w := fun h => hc (Or.inr h)
        apply hn
        by_cases hA : AffSet G r w z w
        · exact hid.mpr (Or.inl ⟨hA, hzx.symm⟩)
        · refine hid.mpr (Or.inr ⟨hA, ?_⟩)
          have hlev : ¬ (sdomCnt G r z + 1 < sdomCnt G r w) := fun h => hA ⟨Idf.base, h⟩
          have hdz : Dom G r z w := hz.2.1
          have hzw : z ≠ w := by rw [hzx]; exact hxy
          have := sdomCnt_lt hdz hzw
          rw [hzx] at hdz
          exact idom_of_level hdz hxy (by rw [hzx] at this hlev; omega)
  · rintro (⟨e, hp, hn⟩ | ⟨hpx, hwy, hc⟩ | ⟨hA, hi, e⟩)
    · refine ⟨Or.inl e, hreach.mpr hp, fun h => ?_⟩
      rcases hid.mp h with ⟨hA, hpz⟩ | ⟨_, hi⟩
      · subst hpz
        exact no_edge_z hx hy hz hA e
      · exact hn hi
    · subst hpx
      subst hwy
      refine ⟨Or.inr ⟨rfl, rfl⟩, hreach.mpr hx, fun h => ?_⟩
      rcases hc with hc | hc
      · rcases hid.mp h with ⟨_, hpz⟩ | ⟨_, hi⟩
        · exact hc hpz.symm
        · have hxz : Dom G r p z := hz.2.2 p (dom_self hx) hi.2.1
          exact hc (dom_antisymm hz.1 hxz)
      · subst hc
        exact h.1 rfl
    · refine ⟨e, hreach.mpr hi.2.1.reach_left, fun h => ?_⟩
      rcases hid.mp h with ⟨_, hpz⟩ | ⟨hnA, _⟩
      · subst hpz
        have := sdomCnt_idom hi
        have := hA.2
        omega
      · exact hnA hA

/-- An edge from an unreachable source changes no walk from the root. -/
theorem walk_ins_dead {S : Fin n → Prop} {k : Nat} (hx : ¬ Reach G r x)
    (q : PthL (G.ins x y) S r v k) : ∃ k', PthL G S r v k' := by
  rcases q.ins_walk with h | ⟨⟨k1, q1⟩, _⟩
  · exact h
  · exact absurd ⟨k1, q1.mono fun _ _ => trivial⟩ hx

/-- **An inserted edge with an unreachable source changes no dominators.** -/
theorem dom_ins_dead (hx : ¬ Reach G r x) : Dom (G.ins x y) r d v ↔ Dom G r d v := by
  constructor
  · rintro ⟨⟨k, q⟩, hn⟩
    obtain ⟨k', q'⟩ := walk_ins_dead hx q
    exact ⟨⟨k', q'⟩, fun ⟨j, t⟩ => hn ⟨j, t.graph_mono fun _ _ e => Or.inl e⟩⟩
  · rintro ⟨⟨k, q⟩, hn⟩
    refine ⟨⟨k, q.graph_mono fun _ _ e => Or.inl e⟩, fun ⟨j, t⟩ => hn ?_⟩
    exact walk_ins_dead hx t

theorem idom_ins_dead (hx : ¬ Reach G r x) : IDom (G.ins x y) r c v ↔ IDom G r c v := by
  unfold IDom
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (dom_ins_dead hx).mp h2, fun e he hd => (dom_ins_dead hx).mp (h3 e he ((dom_ins_dead hx).mpr hd))⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (dom_ins_dead hx).mpr h2, fun e he hd => (dom_ins_dead hx).mpr (h3 e he ((dom_ins_dead hx).mp hd))⟩

theorem jedge_ins_dead (hx : ¬ Reach G r x) : JEdge (G.ins x y) r p w ↔ JEdge G r p w := by
  constructor
  · rintro ⟨e, hp, hn⟩
    have hp0 : Reach G r p := by
      obtain ⟨k, q⟩ := hp
      obtain ⟨k', q'⟩ := walk_ins_dead hx q
      exact ⟨k', q'⟩
    rcases e with e | ⟨hpx, _⟩
    · exact ⟨e, hp0, fun h => hn ((idom_ins_dead hx).mpr h)⟩
    · subst hpx; exact absurd hp0 hx
  · rintro ⟨e, hp, hn⟩
    refine ⟨Or.inl e, ?_, fun h => hn ((idom_ins_dead hx).mp h)⟩
    obtain ⟨k, q⟩ := hp
    exact ⟨k, q.graph_mono fun _ _ e => Or.inl e⟩

/-- The tree relation after the update: affected vertices are re-parented to `z`. -/
@[expose] def treeUpd (T : Fin n → Fin n → Prop) (A : Fin n → Prop) (z : Fin n) :
    Fin n → Fin n → Prop :=
  fun c w => (A w ∧ c = z) ∨ (¬ A w ∧ T c w)

/-- The J-edge relation after the update. -/
@[expose] def jUpd (G' : Graph n) (J T : Fin n → Fin n → Prop) (A : Fin n → Prop) (x y z : Fin n) :
    Fin n → Fin n → Prop :=
  fun p w => J p w ∨ (p = x ∧ w = y ∧ (z ≠ x ∨ x = y)) ∨ (A w ∧ T p w ∧ G' p w)

/-- **`SGL-INC` is correct and linear.**  For an insertion between reachable vertices, `compute_idf`
terminates (in at most `3 n` steps and with work at most `Σ_t 2 (1 + wt t)`), and with
`A = (idf ∪ {y}) ∩ {level > level z + 1}` the updated tree and J-edge relations are exactly the
immediate-dominator and J-edge relations of the new graph. -/
theorem inc_correct (hx : Reach G r x) (hy : Reach G r y) (hz : IsNca G r x y z) (wt : Fin n → Nat) :
    ∃ k s, PB.Run (IDom G r) (JPlus (JEdge G r) x y (z ≠ x ∨ x = y)) (sdomCnt G r) y
        (PB.init (sdomCnt G r y) y) s k ∧
      k ≤ 3 * n ∧ PB.work wt s ≤ PB.workBound wt ∧
      (∀ c w, IDom (G.ins x y) r c w ↔
        treeUpd (IDom G r) (fun w => (w = y ∨ s.idf w) ∧ sdomCnt G r z + 1 < sdomCnt G r w) z c w) ∧
      (∀ p w, JEdge (G.ins x y) r p w ↔
        jUpd (G.ins x y) (JEdge G r) (IDom G r)
          (fun w => (w = y ∨ s.idf w) ∧ sdomCnt G r z + 1 < sdomCnt G r w) x y z p w) := by
  obtain ⟨k, s, rn, hk, hfin, hw⟩ := compute_idf_correct (x := x) hy (z ≠ x ∨ x = y) wt
  have hA : ∀ w, AffSet G r y z w ↔ ((w = y ∨ s.idf w) ∧ sdomCnt G r z + 1 < sdomCnt G r w) := by
    intro w
    unfold AffSet
    rw [hfin w]
  refine ⟨k, s, rn, hk, hw, fun c w => ?_, fun p w => ?_⟩
  · rw [idom_ins_iff hx hy hz c w, hA w]
    exact Iff.rfl
  · rw [inc_jedge hx hy hz p w]
    unfold jUpd
    rw [hA w]

end

end Dom
