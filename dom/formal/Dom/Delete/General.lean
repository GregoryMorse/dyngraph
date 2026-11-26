module

public import Dom.Delete.Kids
public import Dom.Delete.Subtree

/-! Dominance under the removal of an edge *set* (round D06, the generalization needed by the detach replay).

`G' ≤ G` removes the edges `{(a, b) | G a b ∧ ¬ G' a b}`.  The proofs of `Locality`, `Subtree` and `dom_static`
for a single deleted edge `(x, y)` only use the following about the removed edges:

* `hhead` -- every removed edge enters a child `b` of `z` (`IDom G r z b`);
* `hreach` -- every such head is still reachable in `G'`.

The single-edge lemmas are the case `{(x, y)}` with `z = idom y`.  Here the walk surgery splits a `G`-walk at its
*last* removed edge (`PthL.rem_walk`). -/

namespace Dom

public section

variable {n : Nat} {G G' : Graph n} {r z d v c p b a q : Fin n} {S : Fin n → Prop} {u : Fin n} {k : Nat}

/-- A `G`-walk is a `G'`-walk, or it splits at its last removed edge into a `G`-walk ending at the head of a
removed edge and a `G'`-walk from there. -/
theorem PthL.rem_walk (p : PthL G S u v k) :
    PthL G' S u v k ∨
      ∃ b k1 k2, k = k1 + k2 ∧ (∃ a, G a b ∧ ¬ G' a b) ∧ PthL G S u b k1 ∧ PthL G' S b v k2 := by
  induction p with
  | refl s => exact Or.inl (PthL.refl s)
  | step p e s ih =>
    rename_i v0 w0 k0
    by_cases h : G' v0 w0
    · rcases ih with ih | ⟨b, k1, k2, hk, hb, p1, p2⟩
      · exact Or.inl (PthL.step ih h s)
      · exact Or.inr ⟨b, k1, k2 + 1, by omega, hb, p1, PthL.step p2 h s⟩
    · exact Or.inr ⟨w0, k0 + 1, 0, rfl, ⟨v0, e, h⟩, PthL.step p e s, PthL.refl s⟩

/-- Reachability survives the removal when every removed head stays reachable. -/
theorem reach_gen (hreach : ∀ a b, G a b → ¬ G' a b → Reach G' r b)
    (h : Reach G r v) : Reach G' r v := by
  obtain ⟨k, p⟩ := h
  rcases p.rem_walk with q | ⟨b, k1, k2, _, ⟨a, ea, na⟩, _, q2⟩
  · exact ⟨k, q⟩
  · obtain ⟨k0, p0⟩ := hreach a b ea na
    exact ⟨_, p0.append q2⟩

/-- Removing edges only adds dominators (to the vertices that stay reachable). -/
theorem dom_mono_gen (hsub : ∀ a b, G' a b → G a b) (h : Dom G r d v) (hr : Reach G' r v) :
    Dom G' r d v :=
  ⟨hr, fun ⟨k, p⟩ => h.2 ⟨k, p.graph_mono (fun _ _ e => hsub _ _ e)⟩⟩

/-- A walk avoiding `d` to `z` can be rerouted to avoid the removed edges (`z` dominates every removed head). -/
theorem av_rem_z (hhead : ∀ a b, G a b → ¬ G' a b → IDom G r z b) :
    ∀ k, PthL G (fun t => t ≠ d) r z k → AvReach G' r d z := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro p
    rcases p.rem_walk with q | ⟨b, k1, k2, hk, ⟨a, ea, na⟩, p1, _⟩
    · exact ⟨k, q⟩
    · have hb := hhead a b ea na
      rcases p1.avoid_or_split z with q | ⟨j1, j2, hj, q1, q2⟩
      · exact absurd ⟨_, q.mono fun _ h => h.2⟩ hb.2.1.2
      · have hj2 : 0 < j2 := by
          rcases Nat.eq_zero_or_pos j2 with h0 | h0
          · subst h0; exact absurd q2.zero hb.1
          · exact h0
        exact ih j1 (by omega) q1

/-- **Deletion locality for an edge set.** -/
theorem dom_loc_gen (hsub : ∀ a b, G' a b → G a b)
    (hhead : ∀ a b, G a b → ¬ G' a b → IDom G r z b)
    (hreach : ∀ a b, G a b → ¬ G' a b → Reach G' r b)
    (hv : ¬ (Dom G r z v ∧ v ≠ z)) (hr : Reach G r v) :
    Dom G' r d v ↔ Dom G r d v := by
  constructor
  · intro h'
    refine ⟨hr, fun ⟨k, p⟩ => ?_⟩
    by_cases hvz : v = z
    · subst hvz
      exact h'.2 (av_rem_z hhead k p)
    · rcases p.rem_walk with q | ⟨b, k1, k2, _, ⟨a, ea, na⟩, p1, s⟩
      · exact h'.2 ⟨k, q⟩
      · have hb := hhead a b ea na
        have hdb' : Dom G' r d b := ⟨hreach a b ea na, fun ⟨j, t⟩ => h'.2 ⟨_, t.append s⟩⟩
        have hzb' : Dom G' r z b := dom_mono_gen hsub hb.2.1 (hreach a b ea na)
        rcases dom_total hdb' hzb' with hdz | hzd
        · have hdzG : Dom G r d z :=
            ⟨hb.2.1.reach_left, fun ⟨j, t⟩ => hdz.2 (av_rem_z hhead j t)⟩
          exact (dom_trans hdzG hb.2.1).2 ⟨k1, p1⟩
        · have hnz : ¬ Dom G r z v := fun h => hv ⟨h, hvz⟩
          have av : AvReach G r z v := Classical.byContradiction fun h => hnz ⟨hr, h⟩
          obtain ⟨kq, q⟩ := av
          have q' : PthL G' (fun t => t ≠ z) r v kq := by
            rcases q.rem_walk with q' | ⟨b', j1, j2, _, ⟨a', ea', na'⟩, q1, _⟩
            · exact q'
            · exact absurd ⟨_, q1⟩ (hhead a' b' ea' na').2.1.2
          rcases q'.avoid_or_split d with a | ⟨j1, j2, _, c1, _⟩
          · exact h'.2 ⟨_, a.mono fun _ h => h.2⟩
          · exact hzd.2 ⟨_, c1⟩
  · exact fun h => dom_mono_gen hsub h (reach_gen hreach hr)

/-- A walk inside the strict block of `c` is a `G'`-walk when the removed edges never enter the strict block. -/
theorem PthL.sub_avoid (hK : ∀ a b, G a b → Dom G r c b → b ≠ c → G' a b)
    (hS : ∀ t, S t → Dom G r c t ∧ t ≠ c) (q : PthL G S u v k) : PthL G' S u v k := by
  induction q with
  | refl s => exact PthL.refl s
  | step _ e s ih => exact PthL.step ih (hK _ _ e (hS _ s).1 (hS _ s).2) s

/-- **Subtree-internal dominance for an edge set.** -/
theorem dom_sub_gen (hsub : ∀ a b, G' a b → G a b)
    (hK : ∀ a b, G a b → Dom G r c b → b ≠ c → G' a b)
    (hp : Dom G r c p) (hr' : Reach G' r p) :
    Dom G' r d p ↔ Dom G' r d c ∨ (Dom G r c d ∧ Dom G r d p) := by
  have hcp' : Dom G' r c p := dom_mono_gen hsub hp hr'
  constructor
  · intro h
    by_cases hdc : Dom G' r d c
    · exact Or.inl hdc
    refine Or.inr ?_
    by_cases hpc : p = c
    · subst hpc; exact absurd h hdc
    have hrc' : Reach G' r c := hcp'.reach_left
    have hW : AvReach G' r d c := Classical.byContradiction fun hn => hdc ⟨hrc', hn⟩
    obtain ⟨kW, W⟩ := hW
    have hcG : Reach G r c := hp.reach_left
    have hstep : ∀ b', G c b' → Reach G r b' := by
      intro b' eb
      obtain ⟨kc, pc⟩ := hcG
      exact ⟨kc + 1, PthL.step pc eb trivial⟩
    have hcd : Dom G r c d := by
      obtain ⟨kQ, Q⟩ := hr'
      rcases Q.split_last c with a | ⟨k1, k2, _, _, tl⟩
      · exact absurd ⟨_, a.mono fun _ h => h.2⟩ hcp'.2
      · rcases tl with ⟨hv, _⟩ | ⟨b', k2', _, eb, q⟩
        · exact absurd hv hpc
        · have qG : PthL G (fun t => True ∧ t ≠ c) b' p k2' := q.graph_mono (fun _ _ e => hsub _ _ e)
          have qc := tail_in_sub (fun t ht => ht.2) (hstep b' (hsub _ _ eb)) hp hpc qG
          have qc' : PthL G' (fun t => (True ∧ t ≠ c) ∧ Dom G r c t) b' p k2' :=
            qc.sub_avoid hK (fun t ht => ⟨ht.2, ht.1.2⟩)
          rcases qc'.avoid_or_split d with av | ⟨j1, j2, _, t1, _⟩
          · have W' : PthL G' (fun t => t ≠ d) r b' (kW + 1) := PthL.step W eb av.src.2
            exact absurd ⟨_, W'.append (av.mono fun _ h => h.2)⟩ h.2
          · exact t1.tgt.2
    refine ⟨hcd, ⟨hp.reach, fun ⟨kP, P⟩ => ?_⟩⟩
    rcases P.split_last c with a | ⟨k1, k2, _, _, tl⟩
    · exact hp.2 ⟨_, a.mono fun _ h => h.2⟩
    · rcases tl with ⟨hv, _⟩ | ⟨b'', k2'', _, eb, q''⟩
      · exact hpc hv
      · have qc := tail_in_sub (fun t ht => ht.2) (hstep b'' eb) hp hpc q''
        have qc' : PthL G' (fun t => ((t ≠ d) ∧ t ≠ c) ∧ Dom G r c t) b'' p k2'' :=
          qc.sub_avoid hK (fun t ht => ⟨ht.2, ht.1.2⟩)
        have eb' : G' c b'' := hK _ _ eb qc.src.2 qc.src.1.2
        have W' : PthL G' (fun t => t ≠ d) r b'' (kW + 1) :=
          PthL.step W eb' qc'.src.1.1
        exact h.2 ⟨_, W'.append (qc'.mono fun _ h => h.1.1)⟩
  · rintro (hdc | ⟨hcd, hdp⟩)
    · refine ⟨hr', fun ⟨k, q⟩ => ?_⟩
      rcases q.avoid_or_split c with a | ⟨k1, k2, _, q1, _⟩
      · exact hcp'.2 ⟨_, a.mono fun _ h => h.2⟩
      · exact hdc.2 ⟨_, q1⟩
    · exact dom_mono_gen hsub hdp hr'

/-- **Static part for an edge set.** -/
theorem dom_static_gen {Aff : Fin n → Prop} (hsub : ∀ a b, G' a b → G a b)
    (hhead : ∀ a b, G a b → ¬ G' a b → IDom G r z b)
    (hreach : ∀ a b, G a b → ¬ G' a b → Reach G' r b)
    (hcov : ∀ c, IDom G r z c → ¬ Aff c → ∀ d, Dom G' r d c ↔ Dom G r d c)
    (hq : Reach G r q) (hns : ∀ c, Aff c → IDom G r z c → ¬ Dom G r c q) :
    Dom G' r d q ↔ Dom G r d q := by
  by_cases hs : Dom G r z q ∧ q ≠ z
  · obtain ⟨c0, hk, hc0q⟩ := exists_kid hs.1 hs.2
    have hnA : ¬ Aff c0 := fun h => hns c0 h hk hc0q
    have hr' : Reach G' r q := reach_gen hreach hq
    have hK : ∀ a b, G a b → Dom G r c0 b → b ≠ c0 → G' a b := by
      intro a b e hb hne
      by_cases h' : G' a b
      · exact h'
      · exact absurd ⟨hb, hne⟩ (kid_hy (hhead a b e h') hk)
    rw [dom_sub_gen hsub hK hc0q hr', hcov c0 hk hnA d]
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact dom_trans h hc0q
      · exact h
    · intro h
      rcases dom_total hc0q h with h1 | h1
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl h1
  · exact dom_loc_gen hsub hhead hreach hs hq

end

end Dom
