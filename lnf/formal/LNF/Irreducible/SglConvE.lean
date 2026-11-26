module

public import LNF.Irreducible.SglConvD

public section

/-! The Steensgaard-to-SGL converter (round M04, part 2): the type facts.

* `IrrMem` of a level vertex of a cluster component (`irrMem_of_topLv`);
* `Bp v`: `v` is the target of a DFS back edge (the test `do_isBackEdge` of the converter's type rule);
* `bp_cases` (B2): a DFS back edge `y → v` whose source `v` does not dominate lies in a cluster component
  at the level of `v`: every vertex on the tree path from `v` to `y` has all the strict dominators of `v`
  (D3 along the cycle), so the cycle lies in `GE (lv v)`; a single level vertex would force `y ∈ NL v`;
* `bp_of_bj` (B1) and `bp_of_specCl` (B3). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- `v` is the target of a DFS back edge `y → v` with `y ≠ v`. -/
@[expose] def Bp (v : Nat) : Prop := ∃ y, y ≠ v ∧ g.C.edge y v ∧ g.C.jungle.Anc v y

variable {g}

theorem lv_le_of_dom_sub {x y : Nat}
    (h : ∀ d, d ∈ g.verts → d ≠ x → g.Dm d x → d ≠ y ∧ g.Dm d y) : g.lv x ≤ g.lv y := by
  change lev g.C.edge g.r g.verts x ≤ lev g.C.edge g.r g.verts y
  unfold lev
  exact countP_mono_mem g.verts (fun d hd hp => h d hd hp.1 hp.2)

/-- A level vertex of a cluster component is the header or a listed member of a cluster. -/
theorem irrMem_of_topLv {v : Nat} (hv : v ∈ g.verts) (top : g.TopLv (g.lv v) v) : g.IrrMem 0 v := by
  obtain ⟨a0, b0, ca, cb, ne, la, lb⟩ := top
  have cvv : g.Cmp (g.lv v) v v := sccJ_refl (Nat.le_refl _)
  obtain ⟨h, hmin⟩ := exists_cmp_min hv (Nat.le_refl (g.lv v))
  have hh : h ∈ g.verts := g.cmp_mem hv hmin.1
  have lh : g.lv h = g.lv v := g.min_level hv cvv rfl hh hmin
  have hmin2 : g.IsMin (g.Cmp (g.lv h) h) h := by
    rw [lh]; exact isMin_cmp_congr (sccJ_symm hmin.1) hmin
  have vh : g.Cmp (g.lv v) h v := sccJ_trans (sccJ_symm hmin.1) cvv
  have second : ∃ a, a ∈ g.verts ∧ g.lv a = g.lv h ∧ a ≠ h ∧ g.Cmp (g.lv h) h a := by
    by_cases e : a0 = h
    · refine ⟨b0, g.cmp_mem hv cb, by rw [lh]; exact lb, fun e' => ne (e.trans e'.symm), ?_⟩
      rw [lh]; exact sccJ_trans (sccJ_symm hmin.1) cb
    · exact ⟨a0, g.cmp_mem hv ca, by rw [lh]; exact la, e, by rw [lh]; exact sccJ_trans (sccJ_symm hmin.1) ca⟩
  by_cases e : v = h
  · obtain ⟨a, am, la', ah, ca'⟩ := second
    refine ⟨h, a, Nat.zero_le _, ⟨hh, hmin2, ah, ca', Or.inl la', a, am, la', ah, ca'⟩, Or.inl e⟩
  · refine ⟨h, v, Nat.zero_le _, ⟨hh, hmin2, e, by rw [lh]; exact vh, Or.inl lh.symm, second⟩, Or.inr rfl⟩

/-! ### B1: a back-J edge is a DFS back edge -/

theorem bp_of_bj {v z : Nat} (hv : v ∈ g.verts) (b : bj g.C.edge g.r v z) : g.Bp v := by
  obtain ⟨e, ne, d⟩ := b
  have zm : z ∈ g.verts := g.predc z v e hv
  exact ⟨z, ne, e, dom_anc (g.anc z zm) d⟩

/-! ### B2: DFS back edges to a non-cluster vertex are back-J edges -/

/-- Along a path, every vertex whose remaining path reaches the end. -/
theorem reach_with_suffix {R : Nat → Nat → Prop} {x y : Nat} (p : Reach R x y) :
    ∀ b, Reach R x b → Reach R b y → Reach (fun a c => R a c ∧ Reach R c y) x b := by
  intro b px
  induction px with
  | refl => intro _; exact Reach.refl
  | @tail b' c _ e ih =>
    intro hc
    exact Reach.tail (ih (reach_trans (Reach.tail Reach.refl e) hc)) ⟨e, hc⟩

theorem reach_start {P : Nat → Prop} {x y : Nat} (p : Reach (inside g.C.edge P) x y) : P x ∨ x = y := by
  induction p with
  | refl => exact Or.inr rfl
  | @tail b c _ e ih =>
    rcases ih with h | h
    · exact Or.inl h
    · exact Or.inl (h ▸ e.1)

theorem bp_cases {v : Nat} (hv : v ∈ g.verts) (hb : g.Bp v) :
    g.IrrMem 0 v ∨ ∃ z, bj g.C.edge g.r v z := by
  obtain ⟨y, ney, ey, ay⟩ := hb
  by_cases dy : g.Dm v y
  · exact Or.inr ⟨y, ey, ney, dy⟩
  refine Or.inl ?_
  have ym : y ∈ g.verts := g.predc y v ey hv
  have path : Reach (inside g.C.edge (g.C.jungle.Anc v)) v y := tree_reach_inside g.C (ancestor_refl' _ _) ay
  have path2 := reach_with_suffix path y path Reach.refl
  -- every vertex of the path has all strict dominators of `v`
  have strict : ∀ w, Reach (inside g.C.edge (g.C.jungle.Anc v)) w y → g.lv v ≤ g.lv w := by
    intro w pw
    refine g.lv_le_of_dom_sub (fun d dm dne dv => ?_)
    have dne' : ∀ u, g.C.jungle.Anc v u → u ≠ d := by
      intro u au eu
      rw [← eu] at dne dv
      exact dne (ancestor_antisymm' (dom_anc (g.anc v hv) dv) au)
    have toV : Reach (inside g.C.edge (fun u => u ≠ d)) w v :=
      Reach.tail
        (reach_mono (fun a b e => ⟨dne' a e.1, dne' b e.2.1, e.2.2⟩) pw)
        ⟨dne' y ay, dne' v (ancestor_refl' _ _), ey⟩
    have dw : g.Dm d w := dom_of_reach_avoid toV dv
    refine ⟨?_, dw⟩
    intro e'
    have aw : g.C.jungle.Anc v w := by
      rcases reach_start pw with h | h
      · exact h
      · exact h ▸ ay
    exact dne' w aw e'.symm
  have ge : ∀ w, Reach (inside g.C.edge (g.C.jungle.Anc v)) w y → GE g.C.edge g.r g.verts (g.lv v) w :=
    fun w pw => strict w pw
  have fwd : Reach (inside g.C.edge (GE g.C.edge g.r g.verts (g.lv v))) v y := by
    refine reach_mono (fun a b e => ?_) path2
    have ra : Reach (inside g.C.edge (g.C.jungle.Anc v)) a y :=
      reach_trans (Reach.tail Reach.refl e.1) e.2
    exact ⟨ge a ra, ge b e.2, e.1.2.2⟩
  have gv : GE g.C.edge g.r g.verts (g.lv v) v := Nat.le_refl _
  have gy : GE g.C.edge g.r g.verts (g.lv v) y := ge y Reach.refl
  have cy : g.Cmp (g.lv v) v y :=
    ⟨gv, gy, fwd, Reach.tail Reach.refl ⟨gy, gv, ey⟩⟩
  by_cases top : g.TopLv (g.lv v) v
  · exact irrMem_of_topLv hv top
  · exfalso
    have uniq : ∀ w, g.Cmp (g.lv v) v w → g.lv w = g.lv v → w = v := by
      intro w cw lw
      refine Classical.byContradiction fun nw => top ⟨v, w, sccJ_refl gv, cw, fun e => nw e.symm, rfl, lw⟩
    have := (sccJ_top' hv (sccJ_refl gv) uniq) y ym
    rcases this.1 cy with e | nl
    · exact ney e
    · exact dy (nl_dom nl)

/-! ### B3: a cluster header is the target of a DFS back edge -/

theorem bp_of_specCl {h u : Nat} (hs : g.SpecCl h u) : g.Bp h := by
  obtain ⟨hm, hmin, _, _, _, a, am, la, ah, ca⟩ := hs
  have ancAll := g.min_anc hmin
  have back : Reach (inside g.C.edge (GE g.C.edge g.r g.verts (g.lv h))) a h := ca.2.2.2
  have gh : GE g.C.edge g.r g.verts (g.lv h) h := Nat.le_refl _
  have ga : GE g.C.edge g.r g.verts (g.lv h) a := ca.2.1
  rcases reach_first_hit (E := g.C.edge) (P := GE g.C.edge g.r g.verts (g.lv h)) ga ah back with p | ⟨m, pm, em, gm, mh⟩
  · exfalso
    cases p with
    | refl => exact ah rfl
    | tail _ e => exact e.2.1.2 rfl
  · have cm : g.Cmp (g.lv h) h m := by
      refine ⟨gh, gm, ?_, Reach.tail Reach.refl ⟨gm, gh, em⟩⟩
      exact reach_trans ca.2.2.1 (reach_mono (fun x y e => ⟨e.1.1, e.2.1.1, e.2.2⟩) pm)
    exact ⟨m, mh, em, ancAll m cm⟩

end SglCtx

end LNF.Irreducible
