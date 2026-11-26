module

public import LNF.Irreducible.RestructureDel

public section

/-! Restructuring localization, insertion side (`irred:thm:rloc`).

For a tree-adopting insertion `(x,y)` the contracts D3' (only vertices of the post-repair `T'(y)`
change tree parent) and D5 (leaver subtree-locality) confine every change of a stage value to the
claim set `T'(y) ∪ {y} ∪ Anc_{J'}(y)`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- A tree-adopting insertion with the insertion-side DFS contract D3' and D5. -/
structure InsUpdate (C C' : NConf Nat) (x y : Nat) : Prop where
  edge' : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b
  adopt : C'.jungle.parent y = some x
  d3 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → C'.jungle.Anc y u
  d5 : ∀ h, C'.jungle.parent h = C.jungle.parent h → ¬ C'.jungle.Anc y h →
    ¬ C'.jungle.Anc h y → ∀ w, C.jungle.Anc h w → ¬ C'.jungle.Anc h w →
      ¬ LocalBody C.edge (C.jungle.Anc h) h w ∧
      ∀ b, LocalBody C.edge (C.jungle.Anc h) h b → b ≠ h → ¬ C.edge w b

section
variable {C C' : NConf Nat} {x y : Nat}

/-- No gains: a vertex entering `T'(h)` forces `h` into the claim set. -/
theorem InsUpdate.no_gain (U : InsUpdate C C' x y) {h : Nat} (nc1 : ¬ C'.jungle.Anc y h)
    (nc2 : ¬ C'.jungle.Anc h y) {v : Nat} (hv : C'.jungle.Anc h v) : C.jungle.Anc h v := by
  have key : ∀ b, C'.jungle.Anc h b →
      C.jungle.Anc h b ∨ ∃ u, C'.jungle.parent u ≠ C.jungle.parent u ∧ C'.jungle.Anc h u := by
    intro b hb
    induction hb with
    | refl => exact Or.inl (ancestor_refl' C.jungle h)
    | @tail b c path e ih =>
      by_cases same : C'.jungle.parent c = C.jungle.parent c
      · rcases ih with a | ⟨u, mu, hu⟩
        · have e' : C'.jungle.parent c = some b := e
          exact Or.inl (Reach.tail a (by
            show C.jungle.parent c = some b
            rw [← same]; exact e'))
        · exact Or.inr ⟨u, mu, hu⟩
      · exact Or.inr ⟨c, same, Reach.tail path e⟩
  rcases key v hv with a | ⟨u, mu, hu⟩
  · exact a
  · exfalso
    have yu := U.d3 u mu
    have vu := C'.jungle.interval_valid (some u)
    have i1 := iv C'.jungle hu
    have i2 := iv C'.jungle yu
    rcases C'.jungle.interval_laminar (some y) (some h) with c1 | c2 | c3 | c4
    · exact nc1 ((ancestor_iff_interval' C'.jungle y h).mpr c1)
    · exact nc2 ((ancestor_iff_interval' C'.jungle h y).mpr c2)
    · have := C'.jungle.interval_valid (some y); omega
    · have := C'.jungle.interval_valid (some h); omega

/-- Restructuring localization, insertion side: a stage outside the claim set keeps its body and
records. -/
theorem InsUpdate.stage_unchanged (U : InsUpdate C C' x y) (h : Nat)
    (nc1 : ¬ C'.jungle.Anc y h) (nc2 : ¬ C'.jungle.Anc h y) :
    (∀ v, C'.jungle.Anc h v → C.jungle.Anc h v) ∧
    (∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w ↔ LocalBody C.edge (C.jungle.Anc h) h w) ∧
    (∀ w u, Records C'.edge (C'.jungle.Anc h) h w u ↔ Records C.edge (C.jungle.Anc h) h w u) := by
  have sub : ∀ v, C'.jungle.Anc h v → C.jungle.Anc h v := fun v hv => U.no_gain nc1 nc2 hv
  have keep : C'.jungle.parent h = C.jungle.parent h := by
    refine Classical.byContradiction fun ne => nc1 (U.d3 h ne)
  have d5 := U.d5 h keep nc1 nc2
  -- members of `L = T(h) \ T'(h)` are invisible
  have notL : ∀ v, LocalBody C.edge (C.jungle.Anc h) h v → C'.jungle.Anc h v := by
    intro v lb
    refine Classical.byContradiction fun nv => ?_
    exact (d5 v lb.1 nv).1 lb
  have noInto : ∀ w b, LocalBody C.edge (C.jungle.Anc h) h b → b ≠ h → C.edge w b →
      C.jungle.Anc h w → C'.jungle.Anc h w := by
    intro w b lb ne e pw
    refine Classical.byContradiction fun nw => ?_
    exact (d5 w pw nw).2 b lb ne e
  have inside' : ∀ a b, inside C'.edge (C'.jungle.Anc h) a b → inside C.edge (C.jungle.Anc h) a b := by
    rintro a b ⟨pa, pb, e⟩
    refine ⟨sub a pa, sub b pb, ?_⟩
    rcases (U.edge' a b).mp e with e | ⟨rfl, rfl⟩
    · exact e
    · exact absurd pb nc2
  have body : ∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w ↔
      LocalBody C.edge (C.jungle.Anc h) h w := by
    intro w
    constructor
    · rintro ⟨pw, r⟩
      exact ⟨sub w pw, reach_mono inside' r⟩
    · rintro ⟨pw, r⟩
      refine ⟨notL w ⟨pw, r⟩, ?_⟩
      have claim : ∀ b, Reach (inside C.edge (C.jungle.Anc h)) w b →
          LocalBody C.edge (C.jungle.Anc h) h b →
          Reach (inside C'.edge (C'.jungle.Anc h)) w b := by
        intro b rb
        induction rb with
        | refl => intro _; exact Reach.refl
        | @tail b' b rb' e ih =>
          intro lb
          have lb' : LocalBody C.edge (C.jungle.Anc h) h b' :=
            ⟨e.1, reach_trans (Reach.tail Reach.refl e) lb.2⟩
          exact Reach.tail (ih lb') ⟨notL b' lb', notL b lb, (U.edge' b' b).mpr (Or.inl e.2.2)⟩
      exact claim h r ⟨ancestor_refl' C.jungle h, Reach.refl⟩
  refine ⟨sub, body, fun w u => ?_⟩
  unfold Records
  rw [body u]
  constructor
  · rintro ⟨lb, une, e, npw⟩
    have e0 : C.edge w u := by
      rcases (U.edge' w u).mp e with e | ⟨_, rfl⟩
      · exact e
      · exact absurd (notL u lb) nc2
    exact ⟨lb, une, e0, fun pw => npw (noInto w u lb une e0 pw)⟩
  · rintro ⟨lb, une, e, npw⟩
    exact ⟨lb, une, (U.edge' w u).mpr (Or.inl e), fun pw' => npw (sub w pw')⟩

end

end LNF.Irreducible
