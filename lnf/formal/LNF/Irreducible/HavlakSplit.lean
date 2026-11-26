module

public import LNF.Irreducible.ReducibleChar

public section

/-! Havlak's preheader split as a graph transformation (`irred:inline:refined_havlak`, part 2).

`splitE E W pf O` is the graph obtained from `E` by inserting, in front of every triggered vertex `w ∈ W`, the
fresh preheader `pf w`: every edge `v → w` whose source is in the diverted set `O w` (Havlak's non-back
predecessors of `w`) is replaced by `v → pf w`, and `pf w → w` is added.  All triggered vertices are split
simultaneously, exactly as `havlak_fix_loops` returns one set of added/deleted edges.
`SplitData E r W pf O` records the side conditions: the preheaders are distinct, isolated in `E` and not the
root; `O w` is a nonempty set of predecessors of `w`, none dominated by `w`.

Everything in this file is DFS-free, on the dominance relation `DomFrom r`:

* `dom_split`: dominance between original vertices is unchanged by the split;
* `natBody_split`: so are the natural loops of the original vertices;
* `dom_p`: a vertex `h ≠ w` that dominates `w` dominates the preheader `pf w`;
* `not_dom_w_p`, `not_dom_p_source`: `w` does not dominate its preheader, and the preheader dominates none
  of the diverted sources;
* `singleEntry_split`: the split preserves reducibility (`SingleEntry`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The graph after splitting every `w ∈ W` by its fresh preheader `pf w`, diverting the sources `O w`. -/
@[expose] def splitE {V : Type} (E : V → V → Prop) (W : V → Prop) (pf : V → V) (O : V → V → Prop) (a b : V) :
    Prop :=
  (E a b ∧ ¬ (W b ∧ O b a)) ∨ (∃ w, W w ∧ b = pf w ∧ O w a) ∨ (∃ w, W w ∧ a = pf w ∧ b = w)

/-- The vertices that are preheaders. -/
@[expose] def Fr (W : Nat → Prop) (pf : Nat → Nat) (y : Nat) : Prop := ∃ w, W w ∧ y = pf w

structure SplitData (E : Nat → Nat → Prop) (r : Nat) (W : Nat → Prop) (pf : Nat → Nat)
    (O : Nat → Nat → Prop) : Prop where
  fresh_in : ∀ w, W w → ∀ x, ¬ E x (pf w)
  fresh_out : ∀ w, W w → ∀ x, ¬ E (pf w) x
  inj : ∀ w₁ w₂, W w₁ → W w₂ → pf w₁ = pf w₂ → w₁ = w₂
  ne_r : ∀ w, W w → pf w ≠ r
  pred : ∀ w, W w → ∀ a, O w a → E a w
  nonempty : ∀ w, W w → ∃ a, O w a
  notdom : ∀ w, W w → ∀ a, O w a → ¬ DomFrom r E w a

section
variable {E : Nat → Nat → Prop} {W : Nat → Prop} {pf : Nat → Nat} {O : Nat → Nat → Prop} {r : Nat}

theorem SplitData.nf_w (S : SplitData E r W pf O) {w : Nat} (hw : W w) : ¬ Fr W pf w := by
  rintro ⟨w', hw', h⟩
  obtain ⟨a, oa⟩ := S.nonempty w hw
  exact S.fresh_in w' hw' a (h ▸ S.pred w hw a oa)

theorem SplitData.nf_src (S : SplitData E r W pf O) {w a : Nat} (hw : W w) (oa : O w a) :
    ¬ Fr W pf a := by
  rintro ⟨w', hw', h⟩
  exact S.fresh_out w' hw' w (h ▸ S.pred w hw a oa)

theorem SplitData.pf_ne_w (S : SplitData E r W pf O) {w w' : Nat} (hw : W w) (hw' : W w') :
    pf w' ≠ w := fun h => S.nf_w hw ⟨w', hw', h.symm⟩

/-! ### Avoiding walks -/

theorem avoid_to_split (S : SplitData E r W pf O) {d : Nat} (hd : ¬ Fr W pf d) {y : Nat}
    (av : AvoidFrom r E d y) : AvoidFrom r (splitE E W pf O) d y := by
  induction av with
  | root h => exact AvoidFrom.root h
  | @step x y' _ e ne ih =>
    by_cases c : W y' ∧ O y' x
    · exact AvoidFrom.step
        (AvoidFrom.step ih (Or.inr (Or.inl ⟨y', c.1, rfl, c.2⟩)) (fun h => hd ⟨y', c.1, h.symm⟩))
        (Or.inr (Or.inr ⟨y', c.1, rfl, rfl⟩)) ne
    · exact AvoidFrom.step ih (Or.inl ⟨e, c⟩) ne

theorem avoid_from_split (S : SplitData E r W pf O) {d y : Nat}
    (av : AvoidFrom r (splitE E W pf O) d y) :
    (∀ w, W w → y = pf w → ∃ x, O w x ∧ AvoidFrom r E d x) ∧
      (¬ Fr W pf y → AvoidFrom r E d y) := by
  induction av with
  | root h => exact ⟨fun w hw e => absurd e.symm (S.ne_r w hw), fun _ => AvoidFrom.root h⟩
  | @step x y' _ e ne ih =>
    rcases e with ⟨e, _⟩ | ⟨w, hw, hy, ox⟩ | ⟨w, hw, hx, hy⟩
    · have yp : ¬ Fr W pf y' := fun ⟨w, hw, h⟩ => S.fresh_in w hw x (h ▸ e)
      have xp : ¬ Fr W pf x := fun ⟨w, hw, h⟩ => S.fresh_out w hw y' (h ▸ e)
      exact ⟨fun w hw h => absurd ⟨w, hw, h⟩ yp, fun _ => AvoidFrom.step (ih.2 xp) e ne⟩
    · refine ⟨fun w' hw' h => ?_, fun h => absurd ⟨w, hw, hy⟩ h⟩
      have : w = w' := S.inj w w' hw hw' (hy.symm.trans h)
      subst this
      exact ⟨x, ox, ih.2 (S.nf_src hw ox)⟩
    · refine ⟨fun w' hw' h => absurd ⟨w', hw', h⟩ (hy ▸ S.nf_w hw), fun _ => ?_⟩
      obtain ⟨x', ox', ax'⟩ := ih.1 w hw hx
      rw [hy] at ne ⊢
      exact AvoidFrom.step ax' (S.pred w hw x' ox') ne

theorem dom_split (S : SplitData E r W pf O) {d y : Nat} (hd : ¬ Fr W pf d) (hy : ¬ Fr W pf y) :
    DomFrom r (splitE E W pf O) d y ↔ DomFrom r E d y := by
  unfold DomFrom
  exact ⟨fun h a => h (avoid_to_split S hd a), fun h a => h ((avoid_from_split S a).2 hy)⟩

/-- A vertex `h ≠ w` that dominates `w` dominates the preheader of `w`. -/
theorem dom_p (S : SplitData E r W pf O) {w h : Nat} (hw : W w) (hhw : h ≠ w)
    (dw : DomFrom r E h w) : DomFrom r (splitE E W pf O) h (pf w) := by
  intro av
  obtain ⟨x, ox, ax⟩ := (avoid_from_split S av).1 w hw rfl
  exact dw (AvoidFrom.step ax (S.pred w hw x ox) (Ne.symm hhw))

/-- A walk avoiding `w` is a walk of the split graph avoiding the preheader of `w`. -/
theorem avoid_w_to_p (S : SplitData E r W pf O) {w : Nat} (hw : W w) {y : Nat}
    (av : AvoidFrom r E w y) : AvoidFrom r (splitE E W pf O) (pf w) y := by
  induction av with
  | root _ => exact AvoidFrom.root (S.ne_r w hw)
  | @step x y' _ e ne ih =>
    by_cases c : W y' ∧ O y' x
    · have pne : pf y' ≠ pf w := fun h => ne (S.inj y' w c.1 hw h)
      exact AvoidFrom.step (AvoidFrom.step ih (Or.inr (Or.inl ⟨y', c.1, rfl, c.2⟩)) pne)
        (Or.inr (Or.inr ⟨y', c.1, rfl, rfl⟩)) (fun h => S.nf_w c.1 ⟨w, hw, h⟩)
    · exact AvoidFrom.step ih (Or.inl ⟨e, c⟩) (fun h => S.fresh_in w hw x (h ▸ e))

/-- **`w` does not dominate its preheader.** -/
theorem not_dom_w_p (S : SplitData E r W pf O) {w : Nat} (hw : W w) :
    ¬ DomFrom r (splitE E W pf O) w (pf w) := by
  obtain ⟨a, oa⟩ := S.nonempty w hw
  have av : AvoidFrom r E w a := Classical.byContradiction (S.notdom w hw a oa)
  intro d
  exact d (AvoidFrom.step (avoid_to_split S (S.nf_w hw) av)
    (Or.inr (Or.inl ⟨w, hw, rfl, oa⟩)) (fun h => S.nf_w hw ⟨w, hw, h.symm⟩))

/-- **The preheader dominates none of the diverted sources.** -/
theorem not_dom_p_source (S : SplitData E r W pf O) {w a : Nat} (hw : W w) (oa : O w a) :
    ¬ DomFrom r (splitE E W pf O) (pf w) a := by
  intro d
  exact d (avoid_w_to_p S hw (Classical.byContradiction (S.notdom w hw a oa)))

/-! ### Reachability -/

theorem reach_to_split (S : SplitData E r W pf O) {y : Nat} (rv : Reach E r y) :
    Reach (splitE E W pf O) r y := by
  induction rv with
  | refl => exact Reach.refl
  | @tail x y' _ e ih =>
    by_cases c : W y' ∧ O y' x
    · exact Reach.tail (Reach.tail ih (Or.inr (Or.inl ⟨y', c.1, rfl, c.2⟩)))
        (Or.inr (Or.inr ⟨y', c.1, rfl, rfl⟩))
    · exact Reach.tail ih (Or.inl ⟨e, c⟩)

theorem reach_from_split (S : SplitData E r W pf O) {y : Nat}
    (rv : Reach (splitE E W pf O) r y) :
    (∀ w, W w → y = pf w → ∃ x, O w x ∧ Reach E r x) ∧ (¬ Fr W pf y → Reach E r y) := by
  induction rv with
  | refl => exact ⟨fun w hw e => absurd e.symm (S.ne_r w hw), fun _ => Reach.refl⟩
  | @tail x y' _ e ih =>
    rcases e with ⟨e, _⟩ | ⟨w, hw, hy, ox⟩ | ⟨w, hw, hx, hy⟩
    · have yp : ¬ Fr W pf y' := fun ⟨w, hw, h⟩ => S.fresh_in w hw x (h ▸ e)
      have xp : ¬ Fr W pf x := fun ⟨w, hw, h⟩ => S.fresh_out w hw y' (h ▸ e)
      exact ⟨fun w hw h => absurd ⟨w, hw, h⟩ yp, fun _ => Reach.tail (ih.2 xp) e⟩
    · refine ⟨fun w' hw' h => ?_, fun h => absurd ⟨w, hw, hy⟩ h⟩
      have : w = w' := S.inj w w' hw hw' (hy.symm.trans h)
      subst this
      exact ⟨x, ox, ih.2 (S.nf_src hw ox)⟩
    · refine ⟨fun w' hw' h => absurd ⟨w', hw', h⟩ (hy ▸ S.nf_w hw), fun _ => ?_⟩
      obtain ⟨x', ox', ax'⟩ := ih.1 w hw hx
      rw [hy]
      exact Reach.tail ax' (S.pred w hw x' ox')

theorem reach_split (S : SplitData E r W pf O) {y : Nat} (hy : ¬ Fr W pf y) :
    Reach (splitE E W pf O) r y ↔ Reach E r y :=
  ⟨fun h => (reach_from_split S h).2 hy, reach_to_split S⟩

/-! ### Paths inside a dominated region -/

theorem inside_to_split (S : SplitData E r W pf O) {h : Nat} (hh : ¬ Fr W pf h) {x : Nat} :
    ∀ c, Reach (inside E (fun y => DomFrom r E h y)) x c →
      Reach (inside (splitE E W pf O) (fun y => DomFrom r (splitE E W pf O) h y)) x c := by
  intro c rc
  induction rc with
  | refl => exact Reach.refl
  | @tail b c' _ e ih =>
    obtain ⟨pb, pc, eb⟩ := e
    have bp : ¬ Fr W pf b := fun ⟨w, hw, t⟩ => S.fresh_out w hw c' (t ▸ eb)
    have cp : ¬ Fr W pf c' := fun ⟨w, hw, t⟩ => S.fresh_in w hw b (t ▸ eb)
    have pb' := (dom_split S hh bp).mpr pb
    have pc' := (dom_split S hh cp).mpr pc
    by_cases c : W c' ∧ O c' b
    · by_cases hw : h = c'
      · exact absurd (hw ▸ pb) (S.notdom c' c.1 b c.2)
      · have pp := dom_p S c.1 hw pc
        exact Reach.tail (Reach.tail ih ⟨pb', pp, Or.inr (Or.inl ⟨c', c.1, rfl, c.2⟩)⟩)
          ⟨pp, pc', Or.inr (Or.inr ⟨c', c.1, rfl, rfl⟩)⟩
    · exact Reach.tail ih ⟨pb', pc', Or.inl ⟨eb, c⟩⟩

/-- General transfer of paths out of the split graph. -/
theorem inside_from_split (S : SplitData E r W pf O) {P' P : Nat → Prop}
    (tr : ∀ y, ¬ Fr W pf y → P' y → P y) {x : Nat} (hx : ¬ Fr W pf x) {c : Nat}
    (rc : Reach (inside (splitE E W pf O) P') x c) :
    (∀ w, W w → c = pf w → ∃ v, O w v ∧ P v ∧ Reach (inside E P) x v) ∧
      (¬ Fr W pf c → Reach (inside E P) x c) := by
  induction rc with
  | refl => exact ⟨fun w hw e => absurd ⟨w, hw, e⟩ hx, fun _ => Reach.refl⟩
  | @tail b c' _ e ih =>
    obtain ⟨pb, pc, e⟩ := e
    rcases e with ⟨e, _⟩ | ⟨w, hw, hy, ox⟩ | ⟨w, hw, hb, hy⟩
    · have yp : ¬ Fr W pf c' := fun ⟨w, hw, h⟩ => S.fresh_in w hw b (h ▸ e)
      have bp : ¬ Fr W pf b := fun ⟨w, hw, h⟩ => S.fresh_out w hw c' (h ▸ e)
      exact ⟨fun w hw h => absurd ⟨w, hw, h⟩ yp,
        fun _ => Reach.tail (ih.2 bp) ⟨tr b bp pb, tr c' yp pc, e⟩⟩
    · refine ⟨fun w' hw' h => ?_, fun h => absurd ⟨w, hw, hy⟩ h⟩
      have : w = w' := S.inj w w' hw hw' (hy.symm.trans h)
      subst this
      exact ⟨b, ox, tr b (S.nf_src hw ox) pb, ih.2 (S.nf_src hw ox)⟩
    · refine ⟨fun w' hw' h => absurd ⟨w', hw', h⟩ (hy ▸ S.nf_w hw), fun _ => ?_⟩
      obtain ⟨v, ov, pv, rv⟩ := ih.1 w hw hb
      rw [hy] at pc ⊢
      exact Reach.tail rv ⟨pv, tr w (S.nf_w hw) pc, S.pred w hw v ov⟩

theorem inside_iff_split (S : SplitData E r W pf O) {h x : Nat} (hh : ¬ Fr W pf h)
    (hx : ¬ Fr W pf x) :
    Reach (inside (splitE E W pf O) (fun y => DomFrom r (splitE E W pf O) h y)) x h ↔
      Reach (inside E (fun y => DomFrom r E h y)) x h :=
  ⟨fun rc => (inside_from_split S (fun y hy t => (dom_split S hh hy).mp t) hx rc).2 hh,
    inside_to_split S hh h⟩

/-- **The natural loops of the original vertices are unchanged by the split.** -/
theorem natBody_split (S : SplitData E r W pf O) {h x : Nat} (hh : ¬ Fr W pf h) (hx : ¬ Fr W pf x) :
    NatBody (splitE E W pf O) r h x ↔ NatBody E r h x := by
  unfold NatBody
  rw [reach_split S hx, dom_split S hh hx, inside_iff_split S hh hx]

/-! ### Reducibility is preserved -/

theorem reach_last_edge {R : Nat → Nat → Prop} {a b : Nat} (h : Reach R a b) (ne : a ≠ b) :
    ∃ v, R v b := by
  cases h with
  | refl => exact absurd rfl ne
  | tail _ e => exact ⟨_, e⟩

/-- A path leaving a preheader goes through its target. -/
theorem first_out (S : SplitData E r W pf O) {w : Nat} (hw : W w) {T : Nat → Prop} {y : Nat}
    (rc : Reach (inside (splitE E W pf O) T) (pf w) y) :
    y = pf w ∨ (T w ∧ Reach (inside (splitE E W pf O) T) w y) := by
  induction rc with
  | refl => exact Or.inl rfl
  | @tail b c' _ e ih =>
    rcases ih with hb | ⟨tw, rv⟩
    · obtain ⟨_, tc, e'⟩ := e
      rcases e' with ⟨e', _⟩ | ⟨w', hw', _, ox⟩ | ⟨w', hw', hb', hc⟩
      · exact absurd (hb ▸ e') (S.fresh_out w hw c')
      · exact absurd (hb ▸ S.pred w' hw' b ox) (S.fresh_out w hw w')
      · have : w = w' := S.inj w w' hw hw' (hb.symm.trans hb')
        subst this
        rw [hc] at tc ⊢
        exact Or.inr ⟨tc, Reach.refl⟩
    · exact Or.inr ⟨tw, Reach.tail rv e⟩

/-- The edge into a preheader comes from a diverted source. -/
theorem edge_into_p (S : SplitData E r W pf O) {w v : Nat} (hw : W w)
    (e : splitE E W pf O v (pf w)) : O w v := by
  rcases e with ⟨e, _⟩ | ⟨w', hw', h, ox⟩ | ⟨w', hw', _, h⟩
  · exact absurd e (S.fresh_in w hw v)
  · exact (S.inj w' w hw' hw h.symm) ▸ ox
  · exact absurd h (S.pf_ne_w hw' hw)

theorem singleEntry_split (S : SplitData E r W pf O) (se : SingleEntry E r) :
    SingleEntry (splitE E W pf O) r := by
  intro T ⟨x, hx⟩ scc
  by_cases hF : ∃ z, T z ∧ Fr W pf z
  · obtain ⟨z, tz, w0, hw0, hz⟩ := hF
    by_cases other : ∃ y, T y ∧ y ≠ z
    · obtain ⟨y0, hy0, y0z⟩ := other
      -- every preheader in T has its target in T and a diverted source in T
      have fresh_facts : ∀ w, W w → T (pf w) → T w ∧ ∃ v, O w v ∧ T v := by
        intro w hw tp
        have y1 : ∃ y1, T y1 ∧ y1 ≠ pf w := by
          by_cases e : z = pf w
          · exact ⟨y0, hy0, fun h => y0z (h.trans e.symm)⟩
          · exact ⟨z, tz, e⟩
        obtain ⟨y1, ty1, ne1⟩ := y1
        have tw : T w := by
          rcases first_out S hw (scc (pf w) y1 tp ty1) with e | ⟨t, _⟩
          · exact absurd e ne1
          · exact t
        obtain ⟨v, ev⟩ := reach_last_edge (scc y1 (pf w) ty1 tp) ne1
        exact ⟨tw, v, edge_into_p S hw ev.2.2, ev.1⟩
      have tw0 : T w0 := (fresh_facts w0 hw0 (hz ▸ tz)).1
      have scc0 : StronglyConnectedSet' E (fun y => T y ∧ ¬ Fr W pf y) := by
        intro a b ha hb
        exact (inside_from_split S (P' := T) (P := fun y => T y ∧ ¬ Fr W pf y)
          (fun y hy t => ⟨t, hy⟩) ha.2 (scc a b ha.1 hb.1)).2 hb.2
      obtain ⟨d, ⟨dT, dnf⟩, dom⟩ := se _ ⟨w0, tw0, S.nf_w hw0⟩ scc0
      refine ⟨d, dT, fun z' hz' => ?_⟩
      by_cases fz : Fr W pf z'
      · obtain ⟨w', hw', hw'z⟩ := fz
        obtain ⟨tw', v, ov, tv⟩ := fresh_facts w' hw' (hw'z ▸ hz')
        have dw : d ≠ w' := by
          intro e
          exact S.notdom w' hw' v ov (e ▸ dom v ⟨tv, S.nf_src hw' ov⟩)
        rw [hw'z]
        exact dom_p S hw' dw (dom w' ⟨tw', S.nf_w hw'⟩)
      · exact (dom_split S dnf fz).mpr (dom z' ⟨hz', fz⟩)
    · refine ⟨z, tz, fun z' hz' => ?_⟩
      have : z' = z := Classical.byContradiction fun h => other ⟨z', hz', h⟩
      rw [this]
      exact dom_refl r _ z
  · have nof : ∀ y, T y → ¬ Fr W pf y := fun y ty fy => hF ⟨y, ty, fy⟩
    have scc' : StronglyConnectedSet' E T := by
      intro a b ha hb
      exact (inside_from_split S (P' := T) (P := T) (fun y _ t => t) (nof a ha)
        (scc a b ha hb)).2 (nof b hb)
    obtain ⟨d, dT, dom⟩ := se T ⟨x, hx⟩ scc'
    exact ⟨d, dT, fun z hz => (dom_split S (nof d dT) (nof z hz)).mpr (dom z hz)⟩

end

end LNF.Irreducible
