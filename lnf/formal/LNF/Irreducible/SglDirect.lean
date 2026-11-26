module

public import LNF.Irreducible.SglLevels

public section

/-! Direct SGL against the closed-form specification: class structure (round M02, part 1).

`SGL_PROOF_PLAN.md` section 4.  This file proves the graph facts the level-by-level induction of
`sreedhar_gao_lee_loops` needs:

* `nl_class`: if `NL n u` and `lev n = i`, the whole level component `SccJ (i+1) u` lies in `NL n`, so a
  union-find class built at level `i + 1` is collapsed into `n` as a whole;
* `nl_disjoint`: two distinct level-`i` vertices have disjoint natural loops, and neither lies in the
  other's loop; hence the order in which the level-`i` vertices are processed is irrelevant;
* `nl_pred_closed`: every predecessor of a vertex of `NL n` is `n` or in `NL n`, except that a predecessor
  of `n` itself is unconstrained (the "external predecessors" lemma: the only way into the natural loop
  from outside is through the header). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section Classes
variable (C : NConf Nat) (r : Nat) (verts : List Nat)

/-- A level component of depth `lev n + 1` meeting the natural loop of `n` lies inside it. -/
theorem nl_class {n u w : Nat} (hu : NL C.edge r n u)
    (hw : SccJ C.edge r verts (lev C.edge r verts n + 1) u w) : NL C.edge r n w := by
  obtain ⟨un, m, hm, p⟩ := hu
  have wn : w ≠ n := by
    intro e
    have := hw.2.1
    unfold GE at this
    subst e
    omega
  -- `w` reaches `u` inside `G_{≥ lev n + 1}`, which avoids `n` (level `lev n`)
  have avoid : Reach (inside C.edge (fun x => x ≠ n)) w u :=
    reach_GE_avoid (Nat.lt_succ_self _) hw.2.2.2
  exact ⟨wn, m, hm, reach_trans avoid p⟩

/-- Distinct vertices of the same level have disjoint natural loops. -/
theorem nl_disjoint (hall : ∀ x ∈ verts, C.jungle.Anc r x) {n n' u : Nat}
    (hn : n ∈ verts) (hn' : n' ∈ verts) (hu : u ∈ verts) (ne : n ≠ n')
    (lv : lev C.edge r verts n = lev C.edge r verts n')
    (a : NL C.edge r n u) (b : NL C.edge r n' u) : False := by
  have da := nl_dom a
  have db := nl_dom b
  have ax : C.jungle.Anc n u := dom_anc (hall u hu) da
  have bx : C.jungle.Anc n' u := dom_anc (hall u hu) db
  rcases anc_comparable_nat C.jungle ax bx with h | h
  · exact same_level_not_dom C r verts (hall n hn) (hall n' hn') ne hn lv (dom_of_anc_dom h bx da)
  · exact same_level_not_dom C r verts (hall n' hn') (hall n hn) (fun e => ne e.symm) hn' lv.symm
      (dom_of_anc_dom h ax db)

/-- **External predecessors.** A predecessor of a vertex of `NL n` is `n` or lies in `NL n`. -/
theorem nl_pred_closed {n u z : Nat} (hu : NL C.edge r n u) (e : C.edge z u) :
    z = n ∨ NL C.edge r n z := by
  by_cases zn : z = n
  · exact Or.inl zn
  · obtain ⟨un, m, hm, p⟩ := hu
    exact Or.inr ⟨zn, m, hm, reach_trans (Reach.tail Reach.refl ⟨zn, un, e⟩) p⟩

end Classes

/-! ### The context and the semantic facts about level components -/

/-- A rooted graph with a DFS configuration, all of whose vertices are reachable from the root and
whose predecessors are listed: the setting of the views (the reachable-only guard). -/
structure SglCtx where
  C : NConf Nat
  r : Nat
  verts : List Nat
  nodup : verts.Nodup
  anc : ∀ x ∈ verts, C.jungle.Anc r x
  mem : ∀ x, x ∈ verts ↔ Reach C.edge r x
  predc : ∀ a b, C.edge a b → b ∈ verts → a ∈ verts

namespace SglCtx
variable (g : SglCtx)

noncomputable abbrev lv (v : Nat) : Nat := lev g.C.edge g.r g.verts v
abbrev Cmp (j u v : Nat) : Prop := SccJ g.C.edge g.r g.verts j u v
abbrev Dm (d v : Nat) : Prop := DomFrom g.r g.C.edge d v
abbrev prn (v : Nat) : Nat := g.C.jungle.pre (some v)

/-- `m` is the preorder-least element of `S`. -/
@[expose] def IsMin (S : Nat → Prop) (m : Nat) : Prop := S m ∧ ∀ s, S s → g.prn m ≤ g.prn s

theorem isMin_unique {S : Nat → Prop} {m m' : Nat} (a : g.IsMin S m) (b : g.IsMin S m') : m = m' := by
  have h1 := a.2 m' b.1
  have h2 := b.2 m a.1
  have e : g.C.jungle.pre (some m) = g.C.jungle.pre (some m') := Nat.le_antisymm h1 h2
  exact Option.some.inj (g.C.jungle.pre_injective _ _ e)

theorem mem_of_edge {a b : Nat} (h : a ∈ g.verts) (e : g.C.edge a b) : b ∈ g.verts :=
  (g.mem b).2 (Reach.tail ((g.mem a).1 h) e)

theorem mem_of_reach {a b : Nat} (h : a ∈ g.verts) (p : Reach g.C.edge a b) : b ∈ g.verts :=
  (g.mem b).2 (reach_trans ((g.mem a).1 h) p)

theorem mem_pred_reach {a b : Nat} (hb : b ∈ g.verts) (p : Reach g.C.edge a b) : a ∈ g.verts := by
  have key : ∀ y, Reach g.C.edge a y → y ∈ g.verts → a ∈ g.verts := by
    intro y p
    induction p with
    | refl => exact fun h => h
    | @tail b c _ e ih => exact fun hc => ih (g.predc b c e hc)
  exact key b p hb

theorem cmp_mem {j u v : Nat} (hu : u ∈ g.verts) (h : g.Cmp j u v) : v ∈ g.verts :=
  g.mem_of_reach hu (reach_of_inside h.2.2.1)

theorem anc_pre_le {a b : Nat} (h : g.C.jungle.Anc a b) : g.prn a ≤ g.prn b :=
  ((ancestor_iff_interval' g.C.jungle a b).mp h).1

theorem ge_of_dom {d w j : Nat} (hd : d ∈ g.verts) (lvd : g.lv d = j) (dw : g.Dm d w)
    (rw : Reach g.C.edge g.r w) : GE g.C.edge g.r g.verts j w := by
  have h1 := lev_le_of_dom g.C g.r g.verts (g.anc d hd) (g.anc w ((g.mem w).2 rw)) dw hd
  have h2 : lev g.C.edge g.r g.verts d = j := lvd
  unfold GE; omega

/-- Every member of a level component that contains a level-`j` vertex has a level-`j` dominator in
the component. -/
theorem level_dom_in_comp {j v n0 u : Nat} (hn0 : n0 ∈ g.verts) (hk0 : g.Cmp j v n0) (l0 : g.lv n0 = j)
    (hu : u ∈ g.verts) (hku : g.Cmp j v u) :
    ∃ a ∈ g.verts, g.Cmp j v a ∧ g.lv a = j ∧ g.Dm a u := by
  obtain ⟨a, ma, adom, alev⟩ :=
    exists_dom_at_level g.C g.r g.verts g.nodup g.anc (g.lv u) u rfl hu j hku.2.1
  refine ⟨a, ma, ?_, alev, adom⟩
  have n0u : g.Cmp j n0 u := sccJ_trans (sccJ_symm hk0) hku
  by_cases dan : g.Dm a n0
  · by_cases e : a = n0
    · rw [e]; exact hk0
    · exfalso
      have := lev_lt g.C g.r g.verts (g.anc a ma) (g.anc n0 hn0) e dan ma
      have e1 : lev g.C.edge g.r g.verts a = j := alev
      have e2 : lev g.C.edge g.r g.verts n0 = j := l0
      omega
  · rcases reach_through_or_avoid (a := a) n0u.2.2.1 with h | ⟨h1, h2⟩
    · exfalso
      have av : AvoidFrom g.r g.C.edge a n0 := Classical.byContradiction dan
      have key : ∀ y, Reach (inside g.C.edge (fun x => GE g.C.edge g.r g.verts j x ∧ x ≠ a)) n0 y →
          AvoidFrom g.r g.C.edge a y := by
        intro y q
        induction q with
        | refl => exact av
        | @tail b c _ e ih => exact AvoidFrom.step ih e.2.2 e.2.1.2
      exact adom (key u h)
    · have la' : lev g.C.edge g.r g.verts a = j := alev
      have na' : g.Cmp j n0 a := ⟨n0u.1, by unfold GE; omega, h1, reach_trans h2 n0u.2.2.2⟩
      exact sccJ_trans hk0 na'

/-- **Entries land on level-`j` vertices.** An edge from outside a level component that contains a
level-`j` vertex enters it at a vertex of level `j`. -/
theorem entry_level_vertex {j v n0 u z : Nat} (hn0 : n0 ∈ g.verts) (hk0 : g.Cmp j v n0)
    (l0 : g.lv n0 = j) (hu : u ∈ g.verts) (hku : g.Cmp j v u) (e : g.C.edge z u)
    (hz : ¬ g.Cmp j v z) : g.lv u = j := by
  by_cases h : g.lv u = j
  · exact h
  · exfalso
    obtain ⟨a, ma, hka, la, da⟩ := g.level_dom_in_comp hn0 hk0 l0 hu hku
    have au : u ≠ a := fun eq => h (by rw [eq]; exact la)
    have dz : g.Dm a z := dom_pred e da au
    have zmem : z ∈ g.verts := g.predc z u e hu
    have rz : Reach g.C.edge g.r z := (g.mem z).1 zmem
    have gz : GE g.C.edge g.r g.verts j z := g.ge_of_dom ma la dz rz
    have ua : g.Cmp j u a := sccJ_trans (sccJ_symm hku) hka
    have az : Reach (inside g.C.edge (GE g.C.edge g.r g.verts j)) a z :=
      reach_mono (fun x y e => ⟨g.ge_of_dom ma la e.1.1 e.1.2, g.ge_of_dom ma la e.2.1.1 e.2.1.2, e.2.2⟩)
        (reach_inside_dom (E := g.C.edge) ((g.mem z).1 zmem) dz)
    have zu : Reach (inside g.C.edge (GE g.C.edge g.r g.verts j)) z u :=
      Reach.tail Reach.refl ⟨gz, hku.2.1, e⟩
    have uz : g.Cmp j u z := ⟨hku.2.1, gz, reach_trans ua.2.2.1 az, zu⟩
    exact hz (sccJ_trans hku uz)

/-- The preorder-least vertex of a level component containing a level-`j` vertex has level `j`. -/
theorem min_level {j v n0 h : Nat} (hn0 : n0 ∈ g.verts) (hk0 : g.Cmp j v n0) (l0 : g.lv n0 = j)
    (hh : h ∈ g.verts) (hm : g.IsMin (g.Cmp j v) h) : g.lv h = j := by
  obtain ⟨a, ma, hka, la, da⟩ := g.level_dom_in_comp hn0 hk0 l0 hh hm.1
  have ah : g.C.jungle.Anc a h := dom_anc (g.anc h hh) da
  have p1 := g.anc_pre_le ah
  have p2 := hm.2 a hka
  have e : g.C.jungle.pre (some a) = g.C.jungle.pre (some h) := Nat.le_antisymm p1 p2
  have := Option.some.inj (g.C.jungle.pre_injective _ _ e)
  rw [← this]; exact la

/-- A natural-loop vertex lies in the level component of its header. -/
theorem nl_cmp {n u : Nat} (hn : n ∈ g.verts) (hu : u ∈ g.verts) (nl : NL g.C.edge g.r n u) :
    g.Cmp (g.lv n) n u := by
  have geOf : ∀ w, g.Dm n w ∧ Reach g.C.edge g.r w → GE g.C.edge g.r g.verts (g.lv n) w :=
    fun w hw => g.ge_of_dom hn rfl hw.1 hw.2
  have dn : g.Dm n u := nl_dom nl
  have ru : Reach g.C.edge g.r u := (g.mem u).1 hu
  have fwd : Reach (inside g.C.edge (GE g.C.edge g.r g.verts (g.lv n))) n u :=
    reach_mono (fun a b e => ⟨geOf a e.1, geOf b e.2.1, e.2.2⟩)
      (reach_inside_dom (E := g.C.edge) ru dn)
  obtain ⟨_, m, ⟨em, mn, dm⟩, pm⟩ := nl
  have bwd0 := reach_avoid_inside_dom ru pm dm
  have rm : Reach g.C.edge g.r m := reach_trans ru (reach_of_inside pm)
  have bwd : Reach (inside g.C.edge (GE g.C.edge g.r g.verts (g.lv n))) u n :=
    Reach.tail (reach_mono (fun a b e => ⟨geOf a e.1, geOf b e.2.1, e.2.2⟩) bwd0)
      ⟨geOf m ⟨dm, rm⟩, geOf n ⟨dom_refl g.r g.C.edge n, (g.mem n).1 hn⟩, em⟩
  exact ⟨geOf n ⟨dom_refl g.r g.C.edge n, (g.mem n).1 hn⟩, geOf u ⟨dn, ru⟩, fwd, bwd⟩

end SglCtx

end LNF.Irreducible
