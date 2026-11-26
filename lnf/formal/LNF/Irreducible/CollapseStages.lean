module

public import LNF.Irreducible.MarkingCollapse

public section

/-! Stage invariant of the marking collapse (`def:collapse`), proving the body identity
(`lem:body`, stage form) and the subtree-locality half of the record identity (`lem:recid`).

Processing runs over `O`, the vertices in reverse preorder.  `ReachIn G h a c` is a path of
`G` from `a` to `c` all of whose vertices lie in `T(h)`.  The invariant `Stage` carries, for
every processed representative `f`, that its group is exactly `R_f(G)` and that every in-edge
of a non-representative member from outside `T(f)` is a recorded re-entry at `f`. -/

set_option autoImplicit false

namespace LNF.Irreducible

theorem Flow.anc_iff (G : Flow) (a b : Nat) :
    G.anc a b = true ↔ G.pre a ≤ G.pre b ∧ G.post b ≤ G.post a := by
  simp [Flow.anc]

theorem anc_trans {G : Flow} {a b c : Nat} (h1 : G.anc a b = true) (h2 : G.anc b c = true) :
    G.anc a c = true := by
  rw [Flow.anc_iff] at *; omega

theorem anc_refl (G : Flow) (a : Nat) : G.anc a a = true := by
  rw [Flow.anc_iff]; omega

/-- Well-formedness of the timestamps and tree: injective preorder, valid intervals,
laminarity, edges inside `V`, and every proper ancestor `x` of `y` is an ancestor of a tree
parent `p` of `y` (the tree-path input, a property of any DFS jungle). -/
structure Flow.Good (G : Flow) : Prop where
  preInj : ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.pre u = G.pre v → u = v
  postInj : ∀ u ∈ G.verts, ∀ v ∈ G.verts, G.post u = G.post v → u = v
  valid : ∀ v ∈ G.verts, G.pre v < G.post v
  laminar : ∀ u ∈ G.verts, ∀ v ∈ G.verts,
    G.anc u v = true ∨ G.anc v u = true ∨ G.post u < G.pre v ∨ G.post v < G.pre u
  edgeVerts : ∀ a b, G.edge a b = true → a ∈ G.verts ∧ b ∈ G.verts
  treeEdge : ∀ x ∈ G.verts, ∀ y ∈ G.verts, x ≠ y → G.anc x y = true →
    ∃ p ∈ G.verts, G.edge p y = true ∧ G.anc x p = true ∧ G.pre p < G.pre y

theorem anc_of_common {G : Flow} (good : G.Good) {h r u : Nat} (hh : h ∈ G.verts)
    (hr : r ∈ G.verts) (hu : u ∈ G.verts) (lt : G.pre h < G.pre r)
    (ru : G.anc r u = true) (hu' : G.anc h u = true) : G.anc h r = true := by
  have v1 := good.valid u hu
  rw [Flow.anc_iff] at ru hu'
  rcases good.laminar h hh r hr with a | a | a | a
  · exact a
  · rw [Flow.anc_iff] at a; omega
  · omega
  · omega

/-- A path of `G` from `a` to `c` all of whose vertices lie in `T(h)`. -/
inductive ReachIn (G : Flow) (h : Nat) : Nat → Nat → Prop
  | refl {a : Nat} : G.anc h a = true → ReachIn G h a a
  | step {a b c : Nat} : G.anc h a = true → G.edge a b = true → ReachIn G h b c →
      ReachIn G h a c

theorem ReachIn.trans {G : Flow} {h a b c : Nat} (p : ReachIn G h a b) (q : ReachIn G h b c) :
    ReachIn G h a c := by
  induction p with
  | refl _ => exact q
  | step ha e _ ih => exact ReachIn.step ha e (ih q)

theorem ReachIn.lift {G : Flow} {g h a c : Nat} (hg : G.anc h g = true) (p : ReachIn G g a c) :
    ReachIn G h a c := by
  induction p with
  | refl ha => exact ReachIn.refl (anc_trans hg ha)
  | step ha e _ ih => exact ReachIn.step (anc_trans hg ha) e ih

theorem tree_path {G : Flow} (good : G.Good) :
    ∀ (n : Nat) (x y : Nat), G.pre y < n → x ∈ G.verts → y ∈ G.verts → G.anc x y = true →
      ReachIn G x x y := by
  intro n
  induction n with
  | zero => intro x y hn; omega
  | succ n ih =>
    intro x y hn hx hy a
    by_cases e : x = y
    · subst e; exact ReachIn.refl a
    · obtain ⟨p, hp, ed, ap, lt⟩ := good.treeEdge x hx y hy e a
      exact (ih x p (by omega) hx hp ap).trans (ReachIn.step ap ed (ReachIn.refl a))

/-- Stage invariant before processing the head of `R`. -/
structure Stage (G : Flow) (O : List Nat) (st : CState) (R : List Nat) : Prop where
  anc : ∀ v ∈ O, G.anc (st.rho v) v = true
  fix : ∀ v ∈ R, st.rho v = v
  out : ∀ v ∈ O, v ∉ R → st.rho v ∉ R
  mem : ∀ v ∈ O, st.rho v ∈ O
  idem : ∀ v ∈ O, st.rho (st.rho v) = st.rho v
  ent : ∀ g w u, (w, u) ∈ st.ent g →
    G.edge w u = true ∧ G.anc g w = false ∧ w ∈ G.verts ∧ G.anc g u = true ∧ ReachIn G g u g ∧
      u ≠ g
  body : ∀ f ∈ O, f ∉ R → st.rho f = f → ∀ u ∈ O,
    (st.rho u = f ↔ (G.anc f u = true ∧ ReachIn G f u f))
  comp : ∀ f ∈ O, f ∉ R → st.rho f = f → ∀ u ∈ O, st.rho u = f → u ≠ f →
    ∀ a, G.edge a u = true → G.anc f a = false → (a, u) ∈ st.ent f

theorem stage_init (G : Flow) (O : List Nat) : Stage G O CState.init O := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _; exact anc_refl G v
  · intro v _; rfl
  · intro v hv hn; exact absurd hv hn
  · intro v hv; exact hv
  · intro v _; rfl
  · intro g w u m; simp [CState.init] at m
  · intro f hf hn; exact absurd hf hn
  · intro f hf hn; exact absurd hf hn

/-- **Same territory, same representative.** If `x`'s current representative is the settled
`f`, and `w` is both inside `f`'s territory and a real predecessor of `x`, then `w`'s
representative is `f` too: `w`'s edge to `x` extends `x`'s own within-territory reach to `f` by
one step (`ReachIn.step`), so `Stage.body`'s characterization applies to `w` as well. This is
exactly the fact `alg:inc-driver`'s loop-preds interior case needs (that `lf` -- `flh`, which
`flh_eq_rho` identifies with `rho` at the relevant stage -- collapses every territory-interior
predecessor to the same representative as the vertex it feeds). -/
theorem Stage.rho_interior_eq {G : Flow} {O : List Nat} {st : CState} {R : List Nat}
    (S : Stage G O st R) {f : Nat} (fO : f ∈ O) (fR : f ∉ R) (ffix : st.rho f = f)
    {x : Nat} (xO : x ∈ O) (xrho : st.rho x = f)
    {w : Nat} (wO : w ∈ O) (interior : G.anc f w = true) (edge : G.edge w x = true) :
    st.rho w = f := by
  have reachX := ((S.body f fO fR ffix x xO).mp xrho).2
  exact (S.body f fO fR ffix w wO).mpr ⟨interior, ReachIn.step interior edge reachX⟩

theorem Stage.wf {G : Flow} {O : List Nat} {st : CState} {R : List Nat} (S : Stage G O st R)
    (good : G.Good) (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) : Wf G st :=
  ⟨fun v hv => (memO _).mp (S.mem v ((memO v).mpr hv)),
   fun g w u m => by
     obtain ⟨e, _, hw, _⟩ := S.ent g w u m
     exact ⟨hw, (good.edgeVerts w u e).2⟩⟩

/-- Processing context: `O` is in strictly decreasing preorder and splits as
`done ++ h :: R'`. -/
structure Ctx (G : Flow) (O done : List Nat) (h : Nat) (R' : List Nat) : Prop where
  good : G.Good
  memO : ∀ v, v ∈ O ↔ v ∈ G.verts
  eq : O = done ++ h :: R'
  sort : O.Pairwise (fun a b => G.pre b < G.pre a)

theorem Ctx.done_pre {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') : ∀ d ∈ done, G.pre h < G.pre d := by
  have := c.sort
  rw [c.eq, List.pairwise_append] at this
  intro d hd
  exact this.2.2 d hd h (by simp)

theorem Ctx.rest_pre {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') : ∀ b ∈ R', G.pre b < G.pre h := by
  have := c.sort
  rw [c.eq, List.pairwise_append] at this
  have h2 := this.2.1
  rw [List.pairwise_cons] at h2
  exact h2.1

theorem Ctx.h_mem {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') : h ∈ G.verts :=
  (c.memO h).mp (by rw [c.eq]; simp)

theorem Ctx.h_not_rest {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') : h ∉ R' :=
  fun m => by have := c.rest_pre h m; omega

theorem Ctx.done_not {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {d : Nat} (hd : d ∈ done) : d ∉ h :: R' := by
  intro m
  have := c.done_pre d hd
  simp only [List.mem_cons] at m
  rcases m with e | r
  · subst e; omega
  · have := c.rest_pre d r; omega

theorem Ctx.mem_split {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {v : Nat} (hv : v ∈ O) : v ∈ done ∨ v ∈ h :: R' := by
  have hv' := hv
  rw [c.eq] at hv'
  simpa using hv'

/-- A vertex strictly inside `T(h)` is represented by a processed vertex inside `T(h)`. -/
theorem Ctx.rep_facts {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) {w : Nat}
    (hw : w ∈ G.verts) (a : G.anc h w = true) (ne : w ≠ h) :
    st.rho w ∈ done ∧ st.rho (st.rho w) = st.rho w ∧ G.anc h (st.rho w) = true := by
  have hh := c.h_mem
  have a' := (G.anc_iff _ _).mp a
  have lt : G.pre h < G.pre w := by
    have ne' : G.pre h ≠ G.pre w := fun eq => ne (c.good.preInj w hw h hh eq.symm)
    omega
  have wO := (c.memO w).mpr hw
  have wdone : w ∈ done := by
    rcases c.mem_split wO with d | m
    · exact d
    · simp only [List.mem_cons] at m
      rcases m with e | r
      · exact absurd e ne
      · have := c.rest_pre w r; omega
  have rn := S.out w wO (c.done_not wdone)
  have rdone : st.rho w ∈ done := by
    rcases c.mem_split (S.mem w wO) with d | m
    · exact d
    · exact absurd m rn
  exact ⟨rdone, S.idem w wO,
    anc_of_common c.good hh ((c.memO _).mp (S.mem w wO)) hw (c.done_pre _ rdone) (S.anc w wO) a⟩

@[expose] def FactOk (G : Flow) (st : CState) (done : List Nat) (h : Nat) : Item → Prop
  | .b g => G.anc h g = true ∧ g ∈ done ∧ st.rho g = g ∧ ReachIn G h g h
  | .r w u => G.anc h w = false ∧ G.edge w u = true ∧ w ∈ G.verts ∧ G.anc h u = true ∧
      ReachIn G h u h ∧ u ≠ h

theorem fact_ok {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R'))
    {x : Item} (f : Fact G st h x) : FactOk G st done h x := by
  have hh := c.h_mem
  -- common step: group member `w` of representative `g` reaches `u` inside `T(g)`
  have viaGroup : ∀ {w g u : Nat}, w ∈ G.verts → g ∈ done → st.rho g = g → st.rho w = g →
      G.anc h g = true → G.edge w u = true → G.anc h w = true → ReachIn G h u h →
      ReachIn G h g h := by
    intro w g u hw gd gfix hrho hg e aw ru
    have wO := (c.memO w).mpr hw
    have gO : g ∈ O := by rw [c.eq]; simp [gd]
    obtain ⟨ancgw, _⟩ := (S.body g gO (fun m => c.done_not gd m) gfix w wO).mp hrho
    have gv : g ∈ G.verts := (c.memO g).mp gO
    exact (ReachIn.lift hg (tree_path c.good _ g w (Nat.lt_succ_self _) gv hw ancgw)).trans
      (ReachIn.step aw e ru)
  induction f with
  | @seed g hg =>
    simp only [seeds, List.mem_map, List.mem_filter] at hg
    obtain ⟨v, ⟨hv, hb⟩, rfl⟩ := hg
    simp only [Flow.back, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
    obtain ⟨⟨e, vne⟩, av⟩ := hb
    obtain ⟨rd, ri, ra⟩ := c.rep_facts S hv av vne
    refine ⟨ra, rd, ri, ?_⟩
    exact viaGroup hv rd ri rfl ra e av (ReachIn.refl (anc_refl G h))
  | @absorb u w base hw plain anc ne ih =>
    have wne : w ≠ h := by
      intro e; subst e; exact ne (S.fix w (by simp))
    have aw := anc_trans anc (S.anc w ((c.memO w).mpr hw))
    obtain ⟨rd, ri, ra⟩ := c.rep_facts S hw aw wne
    simp only [Flow.plain, Bool.and_eq_true] at plain
    exact ⟨ra, rd, ri, viaGroup hw rd ri rfl ra plain.1.1 aw ih.2.2.2⟩
  | @record u w base hw plain anc ih =>
    refine ⟨?_, ?_, hw, ih.1, ih.2.2.2, fun e => c.done_not ih.2.1 (by rw [e]; simp)⟩
    · cases e : G.anc h w
      · rfl
      · have := (c.rep_facts S hw e (by
          intro eq; subst eq
          rw [S.fix w (by simp)] at anc
          rw [anc_refl G w] at anc; cases anc))
        rw [this.2.2] at anc; cases anc
    · simp only [Flow.plain, Bool.and_eq_true] at plain
      exact plain.1.1
  | @inherit g w u base mem anc ih =>
    obtain ⟨e1, _, e3, e4, e5, e6⟩ := S.ent g w u mem
    refine ⟨anc, e1, e3, anc_trans ih.1 e4, (ReachIn.lift ih.1 e5).trans ih.2.2.2, ?_⟩
    intro e
    have a' := (G.anc_iff _ _).mp e4
    have dp := c.done_pre g ih.2.1
    rw [e] at a'
    omega
  | @reabsorb g w u base mem anc ne ih =>
    obtain ⟨e1, _, e3, e4, e5, _⟩ := S.ent g w u mem
    have wne : w ≠ h := by
      intro e; subst e; exact ne (S.fix w (by simp))
    obtain ⟨rd, ri, ra⟩ := c.rep_facts S e3 anc wne
    exact ⟨ra, rd, ri, viaGroup e3 rd ri rfl ra e1 anc
      ((ReachIn.lift ih.1 e5).trans ih.2.2.2)⟩

/-- One reverse-preorder step: the stage invariant is preserved and the new group of `h` is
exactly `R_h(G)` (the stage form of the body identity, `lem:body`). -/
theorem step_stage {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) :
    Stage G O (step G st h) R' ∧
      ∀ u ∈ O, ((step G st h).rho u = h ↔ (G.anc h u = true ∧ ReachIn G h u h)) := by
  have hh := c.h_mem
  have wf := S.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G st h ↔ Fact G st h x := closureIter_fuel_exact wf
  have bmem : ∀ g, g ∈ bodyOf (closure G st h) ↔ Fact G st h (.b g) :=
    fun g => (mem_bodyOf).trans (hex _)
  have rmem : ∀ w u, (w, u) ∈ recordsOf (closure G st h) ↔ Fact G st h (.r w u) :=
    fun w u => (mem_recordsOf).trans (hex _)
  have fo : ∀ g, g ∈ bodyOf (closure G st h) → FactOk G st done h (.b g) :=
    fun g hg => fact_ok c S ((bmem g).mp hg)
  have contains : ∀ x, (bodyOf (closure G st h)).contains x = true ↔
      x ∈ bodyOf (closure G st h) := fun x => by simp
  have rho : ∀ v, (step G st h).rho v =
      if (bodyOf (closure G st h)).contains (st.rho v) = true then h else st.rho v :=
    fun v => rfl
  have hnb : ¬ (bodyOf (closure G st h)).contains h = true := by
    intro hc
    exact c.done_not ((fo h ((contains h).mp hc)).2.1) (by simp)
  have hR : h ∉ R' := c.h_not_rest
  have rhoh : (step G st h).rho h = h := by
    rw [rho, S.fix h (by simp), if_neg hnb]
  have doneO : ∀ d ∈ done, d ∈ O := fun d hd => by rw [c.eq]; simp [hd]
  have headline : ∀ u ∈ O, ((step G st h).rho u = h ↔ (G.anc h u = true ∧ ReachIn G h u h)) := by
    intro u hu
    constructor
    · intro e
      rw [rho] at e
      by_cases hc : (bodyOf (closure G st h)).contains (st.rho u) = true
      · obtain ⟨a1, gd, gfix, gr⟩ := fo _ ((contains _).mp hc)
        obtain ⟨a2, r2⟩ := (S.body _ (doneO _ gd) (c.done_not gd) gfix u hu).mp rfl
        exact ⟨anc_trans a1 a2, (ReachIn.lift a1 r2).trans gr⟩
      · rw [if_neg hc] at e
        have : u = h := by
          rcases c.mem_split hu with d | m
          · exact absurd (by rw [e]; simp : st.rho u ∈ h :: R') (S.out u hu (c.done_not d))
          · exact (S.fix u m).symm.trans e
        rw [this]
        exact ⟨anc_refl G h, ReachIn.refl (anc_refl G h)⟩
    · rintro ⟨au, ru⟩
      by_cases uh : u = h
      · rw [uh]; exact rhoh
      · have claim : ∀ a z, ReachIn G h a z → z = h → a ≠ h → Fact G st h (.b (st.rho a)) := by
          intro a z p
          induction p with
          | refl _ => intro hz ha; exact absurd hz ha
          | @step a b z ha e rest ih =>
            intro hz ah
            have haV := (c.good.edgeVerts a b e).1
            by_cases bh : b = h
            · rw [bh] at e
              refine Fact.seed ?_
              simp only [seeds, List.mem_map, List.mem_filter]
              refine ⟨a, ⟨haV, ?_⟩, rfl⟩
              simp only [Flow.back, Bool.and_eq_true, bne_iff_ne, ne_eq]
              exact ⟨⟨e, ah⟩, ha⟩
            · have ihb := ih hz bh
              obtain ⟨cb1, cb2, cb3, cb4⟩ := fact_ok c S ihb
              have bV := (c.good.edgeVerts a b e).2
              have bO := (c.memO b).mpr bV
              have aO := (c.memO a).mpr haV
              by_cases ab : a = b
              · rw [ab]; exact ihb
              · by_cases inT : G.anc (st.rho b) a = true
                · have hb := (S.body _ (doneO _ cb2) (c.done_not cb2) cb3 b bO).mp rfl
                  have hbody := (S.body _ (doneO _ cb2) (c.done_not cb2) cb3 a aO).mpr
                    ⟨inT, ReachIn.step inT e hb.2⟩
                  rw [hbody]; exact ihb
                · have inT' : G.anc (st.rho b) a = false := by simpa using inT
                  obtain ⟨rd, ri, ra⟩ := c.rep_facts S haV ha ah
                  have rne : st.rho a ≠ h := fun q => c.done_not rd (by rw [q]; simp)
                  by_cases bc : b = st.rho b
                  · have plain : G.plain a (st.rho b) = true := by
                      have ancb : G.anc b a = false := by
                        cases q : G.anc b a
                        · rfl
                        · have := anc_trans (S.anc b bO) q
                          rw [this] at inT'; cases inT'
                      rw [← bc]
                      simp only [Flow.plain, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne,
                        ne_eq]
                      exact ⟨⟨e, ab⟩, ancb⟩
                    exact Fact.absorb ihb haV plain ra rne
                  · have mem := S.comp (st.rho b) (doneO _ cb2) (c.done_not cb2) cb3 b bO rfl bc
                      a e inT'
                    exact Fact.reabsorb ihb mem ha rne
        have fa := claim u h ru rfl uh
        have : (bodyOf (closure G st h)).contains (st.rho u) = true :=
          (contains _).mpr ((bmem _).mpr fa)
        rw [rho, if_pos this]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, headline⟩
  · intro v hv
    rw [rho]
    by_cases hc : (bodyOf (closure G st h)).contains (st.rho v) = true
    · rw [if_pos hc]
      exact anc_trans (fo _ ((contains _).mp hc)).1 (S.anc v hv)
    · rw [if_neg hc]; exact S.anc v hv
  · intro v hv
    rw [rho]
    have fx := S.fix v (List.mem_cons_of_mem _ hv)
    have nb : ¬ (bodyOf (closure G st h)).contains (st.rho v) = true := by
      intro hc
      have gd := (fo _ ((contains _).mp hc)).2.1
      rw [fx] at gd
      exact c.done_not gd (List.mem_cons_of_mem _ hv)
    rw [if_neg nb, fx]
  · intro v hv hn
    rw [rho]
    by_cases hc : (bodyOf (closure G st h)).contains (st.rho v) = true
    · rw [if_pos hc]; exact hR
    · rw [if_neg hc]
      by_cases e : v = h
      · rw [e, S.fix h (by simp)]; exact hR
      · have nm : v ∉ h :: R' := by
          intro m
          simp only [List.mem_cons] at m
          rcases m with m | m
          · exact e m
          · exact hn m
        exact fun m => S.out v hv nm (List.mem_cons_of_mem _ m)
  · intro v hv
    rw [rho]
    by_cases hc : (bodyOf (closure G st h)).contains (st.rho v) = true
    · rw [if_pos hc]; exact (c.memO h).mpr hh
    · rw [if_neg hc]; exact S.mem v hv
  · intro v hv
    by_cases hc : (bodyOf (closure G st h)).contains (st.rho v) = true
    · have e1 : (step G st h).rho v = h := by rw [rho, if_pos hc]
      rw [e1, rhoh]
    · have e1 : (step G st h).rho v = st.rho v := by rw [rho, if_neg hc]
      have e2 : (step G st h).rho (st.rho v) = st.rho v := by
        rw [rho, S.idem v hv, if_neg hc]
      rw [e1, e2]
  · intro g w u m
    by_cases e : g = h
    · rw [e] at m ⊢
      have m' : (w, u) ∈ recordsOf (closure G st h) := by simpa [step] using m
      obtain ⟨o1, o2, o3, o4, o5, o6⟩ := fact_ok c S ((rmem w u).mp m')
      exact ⟨o2, o1, o3, o4, o5, o6⟩
    · have m' : (w, u) ∈ st.ent g := by simpa [step, e] using m
      exact S.ent g w u m'
  · intro f hf hn hfix u hu
    by_cases fh : f = h
    · rw [fh] at hfix ⊢
      exact headline u hu
    · have nc : ¬ (bodyOf (closure G st h)).contains (st.rho f) = true := by
        intro hc
        have : (step G st h).rho f = h := by rw [rho, if_pos hc]
        exact fh (hfix.symm.trans this)
      have rf : st.rho f = f := by
        have : (step G st h).rho f = st.rho f := by rw [rho, if_neg nc]
        exact this.symm.trans hfix
      have fnot : f ∉ h :: R' := by
        intro m
        simp only [List.mem_cons] at m
        rcases m with m | m
        · exact fh m
        · exact hn m
      constructor
      · intro e
        have nu : ¬ (bodyOf (closure G st h)).contains (st.rho u) = true := by
          intro hc
          have : (step G st h).rho u = h := by rw [rho, if_pos hc]
          exact fh (e.symm.trans this)
        have : (step G st h).rho u = st.rho u := by rw [rho, if_neg nu]
        exact (S.body f hf fnot rf u hu).mp (this.symm.trans e)
      · intro q
        have hq := (S.body f hf fnot rf u hu).mpr q
        have nu : ¬ (bodyOf (closure G st h)).contains (st.rho u) = true := by
          intro hc; rw [hq] at hc; exact nc (by rw [rf]; exact hc)
        rw [rho, if_neg nu, hq]
  · intro f hf hn hfix u hu hrho ufn a ea anf
    by_cases fh : f = h
    · rw [fh] at hrho ufn anf ⊢
      have entEq : (step G st h).ent h = recordsOf (closure G st h) := by simp [step]
      rw [entEq, rmem]
      have ucon : (bodyOf (closure G st h)).contains (st.rho u) = true :=
        Classical.byContradiction fun hc => by
          have e : (step G st h).rho u = st.rho u := by rw [rho, if_neg hc]
          rw [e] at hrho
          rcases c.mem_split hu with d | m
          · exact absurd (by rw [hrho]; simp : st.rho u ∈ h :: R') (S.out u hu (c.done_not d))
          · exact ufn ((S.fix u m).symm.trans hrho)
      have hg := (contains _).mp ucon
      obtain ⟨g1, g2, g3, g4⟩ := fo _ hg
      have haV := (c.good.edgeVerts a u ea).1
      have aO := (c.memO a).mpr haV
      by_cases ug : u = st.rho u
      · have ancu : G.anc h u = true := by rw [ug]; exact g1
        have ne1 : a ≠ u := by
          intro q; rw [q] at anf; rw [ancu] at anf; cases anf
        have anc1 : G.anc u a = false := by
          cases q : G.anc u a
          · rfl
          · have := anc_trans ancu q; rw [this] at anf; cases anf
        have plain : G.plain a (st.rho u) = true := by
          rw [← ug]
          simp only [Flow.plain, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
          exact ⟨⟨ea, ne1⟩, anc1⟩
        have ra : G.anc h (st.rho a) = false := by
          cases q : G.anc h (st.rho a)
          · rfl
          · have := anc_trans q (S.anc a aO); rw [this] at anf; cases anf
        have := Fact.record ((bmem _).mp hg) haV plain ra
        rw [ug]; exact this
      · have anc1 : G.anc (st.rho u) a = false := by
          cases q : G.anc (st.rho u) a
          · rfl
          · have := anc_trans g1 q; rw [this] at anf; cases anf
        have mem := S.comp (st.rho u) (doneO _ g2) (c.done_not g2) g3 u hu rfl ug a ea anc1
        exact Fact.inherit ((bmem _).mp hg) mem anf
    · have nc : ¬ (bodyOf (closure G st h)).contains (st.rho f) = true := by
        intro hc
        have : (step G st h).rho f = h := by rw [rho, if_pos hc]
        exact fh (hfix.symm.trans this)
      have rf : st.rho f = f := by
        have : (step G st h).rho f = st.rho f := by rw [rho, if_neg nc]
        exact this.symm.trans hfix
      have fnot : f ∉ h :: R' := by
        intro m
        simp only [List.mem_cons] at m
        rcases m with m | m
        · exact fh m
        · exact hn m
      have nu : ¬ (bodyOf (closure G st h)).contains (st.rho u) = true := by
        intro hc
        have : (step G st h).rho u = h := by rw [rho, if_pos hc]
        exact fh (hrho.symm.trans this)
      have ru : st.rho u = f := by
        have : (step G st h).rho u = st.rho u := by rw [rho, if_neg nu]
        exact this.symm.trans hrho
      have entEq : (step G st h).ent f = st.ent f := by simp [step, fh]
      rw [entEq]
      exact S.comp f hf fnot rf u hu ru ufn a ea anf

/-- The stage invariant holds after processing any prefix of the order. -/
theorem stage_prefix {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    ∀ (pre : List Nat) (done rest : List Nat) (st : CState), O = done ++ pre ++ rest →
      Stage G O st (pre ++ rest) → Stage G O (pre.foldl (step G) st) rest := by
  intro pre
  induction pre with
  | nil => intro done rest st _ S; simpa using S
  | cons h pre' ih =>
    intro done rest st heq S
    have c : Ctx G O done h (pre' ++ rest) := ⟨good, memO, by simpa using heq, sort⟩
    have S' := (step_stage c (by simpa using S)).1
    simp only [List.foldl_cons]
    exact ih (done ++ [h]) rest _ (by simpa using heq) S'

/-- Stage form of the body identity: when `h` is processed, its new group is exactly
`R_h(G)` (all vertices of `T(h)` reaching `h` inside `T(h)`). -/
theorem stage_body_identity {G : Flow} {O done R' : List Nat} {h : Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    (eq : O = done ++ h :: R') :
    ∀ u ∈ O, ((step G (done.foldl (step G) CState.init) h).rho u = h ↔
      (G.anc h u = true ∧ ReachIn G h u h)) := by
  have s0 : Stage G O CState.init (done ++ h :: R') := by rw [← eq]; exact stage_init G O
  have S := stage_prefix good memO sort done [] (h :: R') CState.init (by simpa using eq) s0
  have c : Ctx G O done h R' := ⟨good, memO, eq, sort⟩
  exact (step_stage c S).2


/-- Header criterion of the body identity: `h` has a back-edge seed iff some vertex other than
`h` reaches `h` inside `T(h)`. -/
theorem header_iff_return {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R')) :
    seeds G st h ≠ [] ↔ ∃ u, u ≠ h ∧ G.anc h u = true ∧ ReachIn G h u h := by
  constructor
  · intro ne
    cases hs : seeds G st h with
    | nil => exact absurd hs ne
    | cons g gs =>
      have hg : g ∈ seeds G st h := by rw [hs]; simp
      simp only [seeds, List.mem_map, List.mem_filter] at hg
      obtain ⟨v, ⟨hv, hb⟩, _⟩ := hg
      simp only [Flow.back, Bool.and_eq_true, bne_iff_ne, ne_eq] at hb
      obtain ⟨⟨e, vne⟩, av⟩ := hb
      exact ⟨v, vne, av, ReachIn.step av e (ReachIn.refl (anc_refl G h))⟩
  · rintro ⟨u, une, au, ru⟩ empty
    have uV : u ∈ G.verts := by
      cases ru with
      | refl => exact absurd rfl une
      | step _ e _ => exact (c.good.edgeVerts _ _ e).1
    have uO := (c.memO u).mpr uV
    have e := ((step_stage c S).2 u uO).mpr ⟨au, ru⟩
    have nb : ∀ g, g ∉ bodyOf (closure G st h) :=
      fun g hg => (body_exists_iff G st h).mp ⟨g, hg⟩ empty
    have nc : ¬ (bodyOf (closure G st h)).contains (st.rho u) = true :=
      fun hc => nb _ (by simpa using hc)
    have e' : (step G st h).rho u = st.rho u := by
      show (if (bodyOf (closure G st h)).contains (st.rho u) = true then h else st.rho u) = _
      rw [if_neg nc]
    rw [e'] at e
    rcases c.mem_split uO with d | m
    · exact S.out u uO (c.done_not d) (by rw [e]; simp)
    · exact une ((S.fix u m).symm.trans e)

/-- Subtree-locality half of the record identity: every record kept by the full collapse is
a graph edge whose source lies in `V` outside the subtree of the header holding it. -/
theorem collapse_records_outside {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    {g w u : Nat} (mem : (w, u) ∈ (collapse G O).ent g) :
    G.edge w u = true ∧ G.anc g w = false ∧ w ∈ G.verts := by
  have S := stage_prefix good memO sort O [] [] CState.init (by simp) (by simpa using stage_init G O)
  obtain ⟨a, b, c, _⟩ := S.ent g w u mem
  exact ⟨a, b, c⟩

end LNF.Irreducible
