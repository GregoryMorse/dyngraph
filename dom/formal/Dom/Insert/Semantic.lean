module

public import Dom.Insert.Walks

/-! The semantic insertion theorem (round D04, part 2): which immediate dominators change and to what.

Insert `(x, y)` between reachable vertices, `z` the nearest common dominator of `x` and `y`.  For a
vertex `w` with immediate dominator `u`:

* if `u` *loses* `w` (`u` does not dominate `x` and a `G`-walk `y ~> w` avoids `u`), the new immediate
  dominator of `w` is `z` (`ins_idom_lost`);
* otherwise it stays `u` (`ins_idom_kept`).

`Affected` is the semantic form of the Sreedhar-Gao-Lee affected set; a later round identifies it with
`({y} ∪ IDF(y)) ∩ {level > level(z)+1}` (the set `compute_idf` returns). -/

namespace Dom

public section

variable {n : Nat} {G : Graph n} {r x y z u w d e : Fin n}

/-- A `G`-walk from `a` to `b` avoiding `d`. -/
@[expose] def AvP (G : Graph n) (d a b : Fin n) : Prop := ∃ k, PthL G (fun t => t ≠ d) a b k

/-- `z` is a nearest common dominator of `x` and `y`. -/
@[expose] def IsNca (G : Graph n) (r x y z : Fin n) : Prop :=
  Dom G r z x ∧ Dom G r z y ∧ ∀ w, Dom G r w x → Dom G r w y → Dom G r w z

/-- The immediate dominator of `w` is lost by the insertion of `(x, y)`. -/
@[expose] def Affected (G : Graph n) (r x y w : Fin n) : Prop :=
  ∃ u, IDom G r u w ∧ ¬ Dom G r u x ∧ AvP G u y w

theorem dom_of_avp (hd : Dom G r d w) (hy : Reach G r y) (h : AvP G d y w) : Dom G r d y := by
  refine ⟨hy, fun ⟨k, p⟩ => ?_⟩
  obtain ⟨k', q⟩ := h
  exact hd.2 ⟨_, p.append q⟩

/-- A walk avoiding the immediate dominator `u` of `w` also avoids every strict dominator `d` of `u`. -/
theorem avp_up (hdu : Dom G r d u) (hne : d ≠ u) (huw : Dom G r u w) (h : AvP G u y w) :
    AvP G d y w := by
  obtain ⟨k, q⟩ := h
  rcases q.avoid_or_split d with q' | ⟨k1, k2, _, _, q2⟩
  · exact ⟨k, q'.mono fun _ hx => hx.2⟩
  · exfalso
    have nud : ¬ Dom G r u d := fun h' => hne (dom_antisymm hdu h')
    have av : AvReach G r u d := Classical.byContradiction fun hn => nud ⟨hdu.reach_left, hn⟩
    obtain ⟨k0, p0⟩ := av
    exact huw.2 ⟨_, p0.append q2⟩

theorem dom_ins_mono {x y : Fin n} (hx : Reach G r x) (hy : Reach G r y)
    (h : Dom (G.ins x y) r d w) : Dom G r d w :=
  ((dom_ins_iff hx hy).mp h).1

/-- **Lost immediate dominator: the new immediate dominator is the nearest common dominator.** -/
theorem ins_idom_lost (hx : Reach G r x) (hy : Reach G r y) (hz : IsNca G r x y z)
    (hu : IDom G r u w) (hl : ¬ Dom G r u x) (ha : AvP G u y w) : IDom (G.ins x y) r z w := by
  have duy : Dom G r u y := dom_of_avp hu.2.1 hy ha
  have dzu : Dom G r z u := by
    rcases dom_total hz.2.1 duy with h | h
    · exact h
    · exact absurd (dom_trans h hz.1) hl
  have nzu : z ≠ u := fun h => hl (h ▸ hz.1)
  have dzw : Dom G r z w := dom_trans dzu hu.2.1
  have nzw : z ≠ w := fun h => by
    subst h
    exact hu.1 (dom_antisymm hu.2.1 dzu)
  have dzx := hz.1
  refine ⟨nzw, (dom_ins_iff hx hy).mpr ⟨dzw, Or.inl dzx⟩, fun e hew he => ?_⟩
  have hew' := (dom_ins_iff hx hy).mp he
  have deu : Dom G r e u := hu.2.2 e hew hew'.1
  have dex : Dom G r e x := by
    rcases hew'.2 with h | h
    · exact h
    · by_cases heu : e = u
      · subst heu; exact absurd ha h
      · exact absurd (avp_up deu heu hu.2.1 ha) h
  have dey : Dom G r e y := dom_trans deu duy
  exact (dom_ins_iff hx hy).mpr ⟨hz.2.2 e dex dey, Or.inl dex⟩

/-- **Kept immediate dominator.** -/
theorem ins_idom_kept (hx : Reach G r x) (hy : Reach G r y) (hu : IDom G r u w)
    (hk : ¬ (¬ Dom G r u x ∧ AvP G u y w)) : IDom (G.ins x y) r u w := by
  have hdom : Dom (G.ins x y) r u w := by
    refine (dom_ins_iff hx hy).mpr ⟨hu.2.1, ?_⟩
    by_cases h : Dom G r u x
    · exact Or.inl h
    · exact Or.inr fun h' => hk ⟨h, h'⟩
  refine ⟨hu.1, hdom, fun e hew he => ?_⟩
  have hem := dom_ins_mono hx hy he
  have deu : Dom G r e u := hu.2.2 e hew hem
  by_cases heu : e = u
  · subst heu; exact dom_self hdom.reach_left
  · rcases dom_total he hdom with h | h
    · exact h
    · exact absurd (dom_antisymm deu (dom_ins_mono hx hy h)) heu

end

end Dom
