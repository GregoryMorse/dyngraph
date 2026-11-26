module

public import SccReach.Proof.IncBatch3

/-! X19, part 4: the state after the merge loop.

`IM.fold` runs the merge loop over the roots of the answer in any order. `Merged` is the summary of the state `s1` after the
loop: the union-find, `sccs` and `dom` are those of the new graph `G` (`FindOK G s1`), the roots of the answer (the `reachset`)
have exact reach sets, and every other root keeps the reach set that was exact for `G1`. -/

namespace SccReach

public section

open Classical

variable {n : Nat}

section fold

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n} {sub : SubResult n} {lw : Fin n → List (Fin n)}

theorem IM.fold (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    (hlw : ∀ v, v ∈ sub.roots → (lw v).Nodup ∧ ∀ w, w ∈ lw v ↔ w ∈ sub.comp v ∧ w ≠ v) :
    ∀ (todo done : List (Fin n)) (s : State n), todo.Nodup → (∀ v, v ∈ todo → v ∈ sub.roots ∧ v ∉ done) →
      (∀ v, v ∈ done → v ∈ sub.roots) → IM G st1 sub done s →
      IM G st1 sub (done ++ todo) (todo.foldl (incStep sub lw) s) := by
  intro todo
  induction todo with
  | nil => intro done s _ _ _ h; simpa using h
  | cons v todo ih =>
    intro done s hnd htodo hdone h
    have hv := htodo v List.mem_cons_self
    have h1 := h.step c hok hlw hdone hv.1 hv.2
    have hnd' := List.nodup_cons.1 hnd
    have := ih (done ++ [v]) (incStep sub lw s v) hnd'.2 (fun w hw => by
        refine ⟨(htodo w (List.mem_cons_of_mem _ hw)).1, fun hh => ?_⟩
        rcases List.mem_append.1 hh with hh | hh
        · exact (htodo w (List.mem_cons_of_mem _ hw)).2 hh
        · exact hnd'.1 ((List.mem_singleton.1 hh) ▸ hw))
      (fun w hw => by
        rcases List.mem_append.1 hw with hw | hw
        · exact hdone w hw
        · exact (List.mem_singleton.1 hw) ▸ hv.1) h1
    simpa [List.append_assoc] using this

end fold

/-- The summary of the state after the merge loop. -/
structure Merged (G1 G : Digraph n) (s1 : State n) (R : VSet n) : Prop where
  fo : FindOK G s1
  R_root : ∀ z, z ∈ R → s1.find z = z
  R_exact : ∀ r, r ∈ R → ∀ t, t ∈ s1.reach r ↔ ∃ u, s1.find u = r ∧ G.Reaches u t
  oldn : ∀ r, r ∈ s1.dom → r ∉ R → ∀ t, t ∈ s1.reach r ↔ ∃ u, s1.find u = r ∧ G1.Reaches u t
  dom_R : ∀ r, r ∈ R → r ∈ s1.dom
  le : ∀ a b, G1.Edge a b → G.Edge a b
  newsrc : ∀ a b, G.Edge a b → ¬ G1.Edge a b → s1.find a ∈ R
  Rclosed : ∀ a b, G.Edge a b → s1.find a ∈ R → s1.find b ∈ R

section final

variable {G1 G Gin : Digraph n} {st1 : State n} {S0 : VSet n} {sub : SubResult n}

theorem IM.final (c : Stage G1 G st1 S0 (Gin.subGraph S0)) (hok : SubOK Gin S0 sub)
    {lroots : List (Fin n)} (hroots : ∀ v, v ∈ lroots ↔ v ∈ sub.roots) {s1 : State n}
    (h : IM G st1 sub lroots s1) : Merged G1 G s1 sub.roots := by
  have F1 : ∀ u v, v ∈ sub.roots → st1.find u ∈ sub.comp v → s1.find u = v := fun u v hv hu =>
    h.find_done v ((hroots v).2 hv) u hu
  have F1' : ∀ u, st1.find u ∈ S0 → ∃ v, v ∈ sub.roots ∧ st1.find u ∈ sub.comp v ∧ s1.find u = v := by
    intro u hu
    obtain ⟨v, hv, hc⟩ := hok.cover _ hu
    exact ⟨v, hv, hc, F1 u v hv hc⟩
  have F2 : ∀ u, st1.find u ∉ S0 → s1.find u = st1.find u := by
    intro u hu
    exact h.find_rest u (fun v hv hc => hu (hok.comp_sub ((hroots v).1 hv) hc))
  have Fiff : ∀ u v, v ∈ sub.roots → (s1.find u = v ↔ st1.find u ∈ sub.comp v) := by
    intro u v hv
    constructor
    · intro e
      by_cases hS : st1.find u ∈ S0
      · obtain ⟨v', hv', hc', e'⟩ := F1' u hS
        have : v' = v := e'.symm.trans e
        exact this ▸ hc'
      · rw [F2 u hS] at e
        exact absurd (e ▸ hok.roots_sub v hv) hS
    · exact F1 u v hv
  have rootS : ∀ y, y ∈ S0 → st1.find y = y := fun y hy => c.root_of_S0 hy
  -- an alive root that is not a root of the answer lies outside `S0` and keeps its members
  have hout : ∀ r, r ∈ s1.dom → r ∉ sub.roots → r ∉ S0 ∧ r ∈ st1.dom ∧ ∀ w, (s1.find w = r ↔ st1.find w = r) := by
    intro r hr hrR
    have hr1 := (h.dom r).1 hr
    have hS : r ∉ S0 := by
      intro hS
      obtain ⟨v, hv, hc⟩ := hok.cover r hS
      exact hrR (hr1.2 v ((hroots v).2 hv) hc ▸ hv)
    refine ⟨hS, hr1.1, fun w => ?_⟩
    constructor
    · intro e
      by_cases hw : st1.find w ∈ S0
      · obtain ⟨v, hv, _, e'⟩ := F1' w hw
        exact absurd (e.symm.trans e' ▸ hv) hrR
      · rw [F2 w hw] at e
        exact e
    · intro e
      rw [F2 w (by rw [e]; exact hS), e]
  have hss : ∀ u u', st1.find u ∈ S0 → st1.find u' ∉ S0 → ¬ G.SameSCC u u' := by
    intro u u' ha hb hs
    rcases hs with rfl | ⟨p, _⟩
    · exact hb ha
    · exact hb (c.closed_reaches ha p)
  have hfo : FindOK G s1 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro u
      by_cases hS : st1.find u ∈ S0
      · obtain ⟨v, hv, hc, e⟩ := F1' u hS
        rw [e]
        exact F1 v v hv (by rw [rootS v (hok.roots_sub v hv)]; exact hok.self_mem hv)
      · rw [F2 u hS]
        have hy : st1.find (st1.find u) = st1.find u := c.inv1.root_idem u
        exact (F2 (st1.find u) (by rw [hy]; exact hS)).trans hy
    · intro r
      rw [h.dom r]
      constructor
      · rintro ⟨hr, hr2⟩
        have hfr : st1.find r = r := (c.inv1.dom_iff r).1 hr
        by_cases hS : r ∈ S0
        · obtain ⟨v, hv, hc⟩ := hok.cover r hS
          have := hr2 v ((hroots v).2 hv) hc
          have e := F1 r v hv (by rw [hfr]; exact hc)
          rw [e]
          exact this.symm
        · rw [F2 r (by rw [hfr]; exact hS), hfr]
      · intro e
        by_cases hS : st1.find r ∈ S0
        · obtain ⟨v, hv, hc, e'⟩ := F1' r hS
          have hrv : r = v := e.symm.trans e'
          subst hrv
          refine ⟨c.S0dom _ (hok.roots_sub r hv), fun v0 hv0 hc0 => ?_⟩
          exact (hok.comp_unique ((hroots v0).1 hv0) hv hc0 (hok.self_mem hv)).symm
        · rw [F2 r hS] at e
          rw [e] at hS
          refine ⟨(c.inv1.dom_iff r).2 e, fun v0 hv0 hc0 => absurd (hok.comp_sub ((hroots v0).1 hv0) hc0) hS⟩
    · intro u u'
      by_cases ha : st1.find u ∈ S0 <;> by_cases hb : st1.find u' ∈ S0
      · obtain ⟨v, hv, hc, e⟩ := F1' u ha
        obtain ⟨v', hv', hc', e'⟩ := F1' u' hb
        have hrel : G.SameSCC u u' ↔ G.SameSCC (st1.find u) (st1.find u') := by
          constructor
          · intro hh
            exact Digraph.sameSCC_trans (Digraph.sameSCC_symm (c.sameSCC_find u))
              (Digraph.sameSCC_trans hh (c.sameSCC_find u'))
          · intro hh
            exact Digraph.sameSCC_trans (c.sameSCC_find u)
              (Digraph.sameSCC_trans hh (Digraph.sameSCC_symm (c.sameSCC_find u')))
        rw [hrel, e, e']
        constructor
        · intro hvv
          subst hvv
          have h1 := ((hok.comp_eq _ hv _).1 hc).2
          have h2 := ((hok.comp_eq _ hv _).1 hc').2
          exact (c.gs_sameSCC_iff ha hb).1 (Digraph.sameSCC_trans (Digraph.sameSCC_symm h1) h2)
        · intro hs
          have h1 := ((hok.comp_eq _ hv _).1 hc).2
          have h2 := ((hok.comp_eq _ hv' _).1 hc').2
          have h3 := (c.gs_sameSCC_iff ha hb).2 hs
          exact hok.roots_unique v v' hv hv'
            (Digraph.sameSCC_trans h1 (Digraph.sameSCC_trans h3 (Digraph.sameSCC_symm h2)))
      · obtain ⟨v, hv, hc, e⟩ := F1' u ha
        rw [e, F2 u' hb]
        constructor
        · intro hvv
          exact absurd (hvv ▸ hok.roots_sub v hv) hb
        · intro hs
          exact absurd hs (hss u u' ha hb)
      · obtain ⟨v', hv', hc', e'⟩ := F1' u' hb
        rw [e', F2 u ha]
        constructor
        · intro hvv
          exact absurd (hvv ▸ hok.roots_sub v' hv') ha
        · intro hs
          exact absurd (Digraph.sameSCC_symm hs) (hss u' u hb ha)
      · rw [F2 u ha, F2 u' hb]
        constructor
        · intro e
          exact (sameSCC_mono' c.le ((c.inv1.find_same u u').1 e))
        · intro hs
          apply (c.inv1.find_same u u').2
          rcases hs with rfl | ⟨p, q⟩
          · exact Digraph.sameSCC_refl _ _
          · exact Or.inr ⟨c.outside_reaches ha hb p, c.outside_reaches hb ha q⟩
    · intro r hr w
      by_cases hrR : r ∈ sub.roots
      · rw [h.scc_done r ((hroots r).2 hrR) w]
        exact (Fiff w r hrR).symm
      · obtain ⟨hS, hr1, hw⟩ := hout r hr hrR
        rw [h.scc_rest r (fun hh => hrR ((hroots r).1 hh)), c.inv1.scc_eq r hr1 w]
        exact (hw w).symm
  have hinR : ∀ a, s1.find a ∈ sub.roots ↔ st1.find a ∈ S0 := by
    intro a
    constructor
    · intro hh
      by_cases hS : st1.find a ∈ S0
      · exact hS
      · rw [F2 a hS] at hh
        exact absurd (hok.roots_sub _ hh) hS
    · intro hS
      obtain ⟨v, hv, _, e⟩ := F1' a hS
      rw [e]
      exact hv
  refine ⟨hfo, ?_, ?_, ?_, ?_, c.le, ?_, ?_⟩
  · intro z hz
    exact F1 z z hz (by rw [rootS z (hok.roots_sub z hz)]; exact hok.self_mem hz)
  · intro r hr t
    rw [h.reach_done r ((hroots r).2 hr) t]
    exact exists_congr fun u => and_congr_left' (Fiff u r hr).symm
  · intro r hr hrR t
    obtain ⟨hS, hr1, hw⟩ := hout r hr hrR
    rw [h.reach_rest r (fun hh => hrR ((hroots r).1 hh)), c.inv1.reach_eq r hr1 t]
    exact exists_congr fun u => and_congr_left' (hw u).symm
  · intro r hr
    refine (h.dom r).2 ⟨c.S0dom _ (hok.roots_sub r hr), fun v0 hv0 hc0 => ?_⟩
    exact (hok.comp_unique ((hroots v0).1 hv0) hr hc0 (hok.self_mem hr)).symm
  · intro a b e hn
    exact (hinR a).2 (c.newsrc a b e hn)
  · intro a b e h1
    exact (hinR b).2 (c.closed a b e ((hinR a).1 h1))

end final

end

end SccReach
