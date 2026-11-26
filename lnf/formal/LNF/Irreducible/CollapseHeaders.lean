module

public import LNF.Irreducible.CollapseStages

public section

/-! Header forest of the marking collapse.  `Chain st v w` is the immediate-header chain
`v, H(v), H(H(v)), ...` reaching `w`; the paper's transitive body is
`TB(h) = {u : Chain u h}`.  The invariant `HStage` tracks it alongside `Stage` and the final
theorem identifies `{h} ∪ TB(h)` with `R_h(G)` for every processed `h`. -/

set_option autoImplicit false

namespace LNF.Irreducible

inductive Chain (st : CState) : Nat → Nat → Prop
  | refl (v : Nat) : Chain st v v
  | step {v p w : Nat} : st.hdr v = some p → Chain st p w → Chain st v w

theorem Chain.trans {st : CState} {a b c : Nat} (p : Chain st a b) (q : Chain st b c) :
    Chain st a c := by
  induction p with
  | refl _ => exact q
  | step e _ ih => exact Chain.step e (ih q)

theorem Chain.unique {st : CState} {v w w' : Nat} (p : Chain st v w) (q : Chain st v w')
    (hw : st.hdr w = none) (hw' : st.hdr w' = none) : w = w' := by
  induction p generalizing w' with
  | refl _ =>
    cases q with
    | refl _ => rfl
    | step e _ => rw [hw] at e; cases e
  | step e r ih =>
    cases q with
    | refl _ => rw [hw'] at e; cases e
    | step e' q' =>
      rw [e] at e'
      cases e'
      exact ih q' hw hw'

structure HStage (G : Flow) (O : List Nat) (st : CState) (R : List Nat) : Prop where
  hdr0 : ∀ v ∈ O, (st.hdr v = none ↔ st.rho v = v)
  chain : ∀ v ∈ O, Chain st v (st.rho v)
  hdrDone : ∀ v p, st.hdr v = some p → p ∈ O ∧ p ∉ R
  tb : ∀ h ∈ O, h ∉ R → ∀ u ∈ O, (Chain st u h ↔ (G.anc h u = true ∧ ReachIn G h u h))
  hdrAnc : ∀ v p, st.hdr v = some p → G.anc p v = true ∧ p ≠ v
  compAll : ∀ f ∈ O, f ∉ R → ∀ u ∈ O, u ≠ f → (G.anc f u = true ∧ ReachIn G f u f) →
    ∀ a, G.edge a u = true → G.anc f a = false → (a, u) ∈ st.ent f

theorem hstage_init (G : Flow) (O : List Nat) : HStage G O CState.init O := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v _; simp [CState.init]
  · intro v _; exact Chain.refl v
  · intro v p e; simp [CState.init] at e
  · intro h hh hn; exact absurd hh hn
  · intro v p e; simp [CState.init] at e
  · intro f hf hn; exact absurd hf hn

theorem hstage_step {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}
    (c : Ctx G O done h R') {st : CState} (S : Stage G O st (h :: R'))
    (HS : HStage G O st (h :: R')) :
    HStage G O (step G st h) R' := by
  have hh := c.h_mem
  have wf := S.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G st h ↔ Fact G st h x := closureIter_fuel_exact wf
  have bmem : ∀ g, g ∈ bodyOf (closure G st h) ↔ Fact G st h (.b g) :=
    fun g => (mem_bodyOf).trans (hex _)
  have fo : ∀ g, g ∈ bodyOf (closure G st h) → FactOk G st done h (.b g) :=
    fun g hg => fact_ok c S ((bmem g).mp hg)
  have contains : ∀ x, (bodyOf (closure G st h)).contains x = true ↔
      x ∈ bodyOf (closure G st h) := fun x => by simp
  have rho : ∀ v, (step G st h).rho v =
      if (bodyOf (closure G st h)).contains (st.rho v) = true then h else st.rho v :=
    fun v => rfl
  have hdr : ∀ v, (step G st h).hdr v =
      if (bodyOf (closure G st h)).contains v = true ∧ v ≠ h then some h else st.hdr v := by
    intro v
    show (if ((bodyOf (closure G st h)).contains v && v != h) = true then some h else st.hdr v) = _
    simp
  have doneO : ∀ d ∈ done, d ∈ O := fun d hd => by rw [c.eq]; simp [hd]
  have bodyFacts : ∀ g ∈ bodyOf (closure G st h), g ∈ done ∧ g ∈ O ∧ st.rho g = g ∧
      st.hdr g = none ∧ g ≠ h := by
    intro g hg
    obtain ⟨_, gd, gfix, _⟩ := fo g hg
    refine ⟨gd, doneO g gd, gfix, ?_, ?_⟩
    · exact (HS.hdr0 g (doneO g gd)).mpr gfix
    · intro e; rw [e] at gd; exact c.done_not gd (by simp)
  have hnb : h ∉ bodyOf (closure G st h) := fun m => (bodyFacts h m).2.2.2.2 rfl
  have hR : h ∉ R' := c.h_not_rest
  have hdrh : st.hdr h = none := (HS.hdr0 h ((c.memO h).mpr hh)).mpr (S.fix h (by simp))
  -- hdr only grows at body elements, whose old header was `none`
  have keep : ∀ v p, st.hdr v = some p → (step G st h).hdr v = some p := by
    intro v p e
    rw [hdr]
    by_cases hb : (bodyOf (closure G st h)).contains v = true ∧ v ≠ h
    · have := (bodyFacts v ((contains v).mp hb.1)).2.2.2.1
      rw [e] at this; cases this
    · rw [if_neg hb]; exact e
  have mono : ∀ v w, Chain st v w → Chain (step G st h) v w := by
    intro v w p
    induction p with
    | refl _ => exact Chain.refl _
    | step e _ ih => exact Chain.step (keep _ _ e) ih
  have terminal : (step G st h).hdr h = none := by
    rw [hdr, if_neg (fun hb => hb.2 rfl)]; exact hdrh
  have back : ∀ v w, Chain (step G st h) v w → w ≠ h → Chain st v w := by
    intro v w p
    induction p with
    | refl _ => intro _; exact Chain.refl _
    | @step v p w e r ih =>
      intro wh
      rw [hdr] at e
      by_cases hb : (bodyOf (closure G st h)).contains v = true ∧ v ≠ h
      · rw [if_pos hb] at e
        cases e
        cases r with
        | refl _ => exact absurd rfl wh
        | step e2 _ => rw [terminal] at e2; cases e2
      · rw [if_neg hb] at e
        exact Chain.step e (ih wh)
  obtain ⟨S', headline⟩ := step_stage c S
  have headline_rho : ∀ u ∈ O, (step G st h).rho u = h → u ≠ h →
      (bodyOf (closure G st h)).contains (st.rho u) = true := by
    intro u hu e une
    apply Classical.byContradiction
    intro nc
    rw [rho, if_neg nc] at e
    rcases c.mem_split hu with d | m
    · exact S.out u hu (c.done_not d) (by rw [e]; simp)
    · exact une ((S.fix u m).symm.trans e)
  have rhoh : (step G st h).rho h = h := by
    rw [rho, S.fix h (by simp), if_neg (fun hc => hnb ((contains h).mp hc))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- hdr0
    intro v hv
    rw [hdr, rho]
    by_cases hb : (bodyOf (closure G st h)).contains v = true ∧ v ≠ h
    · have := bodyFacts v ((contains v).mp hb.1)
      rw [if_pos hb, if_pos (by rw [this.2.2.1]; exact hb.1)]
      constructor
      · intro e; cases e
      · intro e; exact absurd e.symm hb.2
    · rw [if_neg hb]
      by_cases hc : (bodyOf (closure G st h)).contains (st.rho v) = true
      · rw [if_pos hc]
        by_cases vh : v = h
        · rw [vh]; simp [hdrh]
        · constructor
          · intro e
            have rv := (HS.hdr0 v hv).mp e
            exact absurd ⟨by rw [← rv]; exact hc, vh⟩ hb
          · intro e; exact absurd e.symm vh
      · rw [if_neg hc]; exact HS.hdr0 v hv
  · -- chain
    intro v hv
    by_cases hc : (bodyOf (closure G st h)).contains (st.rho v) = true
    · have e1 : (step G st h).rho v = h := by rw [rho, if_pos hc]
      rw [e1]
      have gb := (bodyFacts _ ((contains _).mp hc))
      refine (mono _ _ (HS.chain v hv)).trans (Chain.step ?_ (Chain.refl h))
      rw [hdr, if_pos ⟨hc, gb.2.2.2.2⟩]
    · have e1 : (step G st h).rho v = st.rho v := by rw [rho, if_neg hc]
      rw [e1]; exact mono _ _ (HS.chain v hv)
  · -- hdrDone
    intro v p e
    rw [hdr] at e
    by_cases hb : (bodyOf (closure G st h)).contains v = true ∧ v ≠ h
    · rw [if_pos hb] at e
      cases e
      exact ⟨(c.memO h).mpr hh, hR⟩
    · rw [if_neg hb] at e
      obtain ⟨po, pn⟩ := HS.hdrDone v p e
      exact ⟨po, fun m => pn (List.mem_cons_of_mem _ m)⟩
  · -- tb
    intro h' h'O h'n u uO
    have hcases : h' = h ∨ h' ∈ done := by
      rcases c.mem_split h'O with d | m
      · exact Or.inr d
      · simp only [List.mem_cons] at m
        rcases m with m | m
        · exact Or.inl m
        · exact absurd m h'n
    rcases hcases with e | d
    · rw [e]
      have hR_h := headline u uO
      constructor
      · intro p
        have claim : ∀ a z, Chain (step G st h) a z → z = h → a ∈ O →
            (G.anc h a = true ∧ ReachIn G h a h) := by
          intro a z p
          induction p with
          | refl _ =>
            intro hz _; rw [hz]
            exact ⟨anc_refl G h, ReachIn.refl (anc_refl G h)⟩
          | @step a q z e r ih =>
            intro hz aO
            rw [hdr] at e
            by_cases hb : (bodyOf (closure G st h)).contains a = true ∧ a ≠ h
            · have gb := fo a ((contains a).mp hb.1)
              exact ⟨gb.1, gb.2.2.2⟩
            · rw [if_neg hb] at e
              obtain ⟨qO, qn⟩ := HS.hdrDone a q e
              have rq := (headline q qO).mpr (ih hz qO)
              have qh : q ≠ h := fun m => qn (by rw [m]; simp)
              have qc := headline_rho q qO rq qh
              have e2 : Chain st q (st.rho q) := HS.chain q qO
              have e3 : Chain st a (st.rho a) := HS.chain a aO
              have e4 : Chain st a (st.rho q) := Chain.step e e2
              have rho_ne : st.hdr (st.rho q) = none :=
                (HS.hdr0 _ (S.mem q qO)).mpr (S.idem q qO)
              have rho_ne' : st.hdr (st.rho a) = none :=
                (HS.hdr0 _ (S.mem a aO)).mpr (S.idem a aO)
              have same := Chain.unique e3 e4 rho_ne' rho_ne
              have ac : (bodyOf (closure G st h)).contains (st.rho a) = true := by
                rw [same]; exact qc
              exact (headline a aO).mp (by rw [rho, if_pos ac])
        exact claim u h p rfl uO
      · intro r
        have e1 := (headline u uO).mpr r
        by_cases uh : u = h
        · rw [uh]; exact Chain.refl h
        · have uc := headline_rho u uO e1 uh
          have gb := bodyFacts _ ((contains _).mp uc)
          have hd : (step G st h).hdr (st.rho u) = some h := by
            rw [hdr, if_pos ⟨uc, gb.2.2.2.2⟩]
          exact (mono _ _ (HS.chain u uO)).trans (Chain.step hd (Chain.refl h))
    · have hne : h' ≠ h := fun e => c.done_not d (by rw [e]; simp)
      have old := HS.tb h' h'O (c.done_not d) u uO
      constructor
      · intro p; exact old.mp (back _ _ p hne)
      · intro r; exact mono _ _ (old.mpr r)

  · -- hdrAnc
    intro v p e
    rw [hdr] at e
    by_cases hb : (bodyOf (closure G st h)).contains v = true ∧ v ≠ h
    · rw [if_pos hb] at e
      cases e
      exact ⟨(fo v ((contains v).mp hb.1)).1, fun q => hb.2 q.symm⟩
    · rw [if_neg hb] at e
      exact HS.hdrAnc v p e
  · -- compAll
    intro f fO fn u uO une r a ea anf
    have hcases : f = h ∨ f ∈ done := by
      rcases c.mem_split fO with d | m
      · exact Or.inr d
      · simp only [List.mem_cons] at m
        rcases m with m | m
        · exact Or.inl m
        · exact absurd m fn
    rcases hcases with e | d
    · rw [e] at fn une r anf ⊢
      exact S'.comp h ((c.memO h).mpr hh) fn rhoh u uO ((headline u uO).mpr r) une a ea anf
    · have fh : f ≠ h := fun e => c.done_not d (by rw [e]; simp)
      have entEq : (step G st h).ent f = st.ent f := by simp [step, fh]
      rw [entEq]
      exact HS.compAll f fO (c.done_not d) u uO une r a ea anf

theorem hstage_prefix {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    ∀ (pre : List Nat) (done rest : List Nat) (st : CState), O = done ++ pre ++ rest →
      Stage G O st (pre ++ rest) → HStage G O st (pre ++ rest) →
      Stage G O (pre.foldl (step G) st) rest ∧ HStage G O (pre.foldl (step G) st) rest := by
  intro pre
  induction pre with
  | nil => intro done rest st _ S HS; simpa using ⟨S, HS⟩
  | cons h pre' ih =>
    intro done rest st heq S HS
    have c : Ctx G O done h (pre' ++ rest) := ⟨good, memO, by simpa using heq, sort⟩
    have S0 : Stage G O st (h :: (pre' ++ rest)) := by simpa using S
    have HS0 : HStage G O st (h :: (pre' ++ rest)) := by simpa using HS
    have S' := (step_stage c S0).1
    have HS' := hstage_step c S0 HS0
    simp only [List.foldl_cons]
    exact ih (done ++ [h]) rest _ (by simpa using heq) S' HS'

/-- Transitive-body identity (`lem:body`): after the full collapse, for every vertex `h`,
`{h} ∪ TB(h) = R_h(G)`, where `TB(h)` is the set of vertices whose header chain reaches `h`. -/
theorem transitive_body_identity {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    {h u : Nat} (hh : h ∈ O) (uu : u ∈ O) :
    Chain (collapse G O) u h ↔ (G.anc h u = true ∧ ReachIn G h u h) := by
  have := (hstage_prefix good memO sort O [] [] CState.init (by simp)
    (by simpa using stage_init G O) (by simpa using hstage_init G O)).2
  exact this.tb h hh (by simp) u uu

/-- Record identity (`lem:recid`): after the full collapse, a pair `(w,u)` is recorded at the
header `g` exactly when `u` is a transitive member of `g` other than `g` and `w` is a
predecessor of `u` outside `T(g)`. -/
theorem record_identity {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    {g w u : Nat} (gO : g ∈ O) (uO : u ∈ O) :
    (w, u) ∈ (collapse G O).ent g ↔
      (u ≠ g ∧ Chain (collapse G O) u g ∧ G.edge w u = true ∧ G.anc g w = false) := by
  have fin := (hstage_prefix good memO sort O [] [] CState.init (by simp)
    (by simpa using stage_init G O) (by simpa using hstage_init G O))
  constructor
  · intro m
    obtain ⟨e1, e2, _, e4, e5, e6⟩ := fin.1.ent g w u m
    exact ⟨e6, (fin.2.tb g gO (by simp) u uO).mpr ⟨e4, e5⟩, e1, e2⟩
  · rintro ⟨une, ch, e, anf⟩
    exact fin.2.compAll g gO (by simp) u uO une ((fin.2.tb g gO (by simp) u uO).mp ch) w e anf

theorem foldl_typ_ent (G : Flow) : ∀ (l : List Nat) (st : CState) (v : Nat), v ∉ l →
    (l.foldl (step G) st).typ v = st.typ v ∧ (l.foldl (step G) st).ent v = st.ent v := by
  intro l
  induction l with
  | nil => intro st v _; exact ⟨rfl, rfl⟩
  | cons a l ih =>
    intro st v hv
    have va : v ≠ a := fun e => hv (by rw [e]; simp)
    have vl : v ∉ l := fun m => hv (List.mem_cons_of_mem _ m)
    obtain ⟨t, e⟩ := ih (step G st a) v vl
    simp only [List.foldl_cons]
    refine ⟨t.trans ?_, e.trans ?_⟩ <;> simp [step, va]

theorem fin_ent_edge {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a))
    {g w u : Nat} (m : (w, u) ∈ (collapse G O).ent g) : G.edge w u = true := by
  have fin := (hstage_prefix good memO sort O [] [] CState.init (by simp)
    (by simpa using stage_init G O) (by simpa using hstage_init G O))
  exact (fin.1.ent g w u m).1

/-- The type claim of `lem:recid`: `T[h] = IRREDUCIBLE` iff some transitive member of `h`
other than `h` has a predecessor outside `T(h)`. -/
theorem irreducible_iff_outside_predecessor {G : Flow} {O done R' : List Nat} {h : Nat}
    (good : G.Good) (memO : ∀ v, v ∈ O ↔ v ∈ G.verts)
    (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) (eq : O = done ++ h :: R') :
    (collapse G O).typ h = .irreducible ↔
      ∃ u, u ≠ h ∧ Chain (collapse G O) u h ∧ ∃ w, G.edge w u = true ∧ G.anc h w = false := by
  have c : Ctx G O done h R' := ⟨good, memO, eq, sort⟩
  have hO : h ∈ O := (c.memO h).mpr c.h_mem
  have split : collapse G O =
      R'.foldl (step G) (step G (done.foldl (step G) CState.init) h) := by
    subst eq; unfold collapse; rw [List.foldl_append]; rfl
  obtain ⟨t, e⟩ := foldl_typ_ent G R' (step G (done.foldl (step G) CState.init) h) h c.h_not_rest
  have typEq : (collapse G O).typ h = (step G (done.foldl (step G) CState.init) h).typ h := by
    rw [split]; exact t
  have entEq : (collapse G O).ent h = recordsOf (closure G (done.foldl (step G) CState.init) h) := by
    rw [split, e]; simp [step]
  rw [typEq, step_typ_irreducible_iff, ← entEq]
  constructor
  · intro ne
    cases hl : (collapse G O).ent h with
    | nil => exact absurd hl ne
    | cons p ps =>
      obtain ⟨w, u⟩ := p
      have m : (w, u) ∈ (collapse G O).ent h := by rw [hl]; simp
      have uO : u ∈ O := by
        have := fin_ent_edge good memO sort m
        exact (memO u).mpr (good.edgeVerts w u this).2
      obtain ⟨une, ch, ed, anf⟩ := (record_identity good memO sort hO uO).mp m
      exact ⟨u, une, ch, w, ed, anf⟩
  · rintro ⟨u, une, ch, w, ed, anf⟩ empty
    have uO : u ∈ O := (memO u).mpr (good.edgeVerts w u ed).2
    have m := (record_identity good memO sort hO uO).mpr ⟨une, ch, ed, anf⟩
    rw [empty] at m
    simp at m

/-- Header criterion of `lem:body` at the final collapse: `h` is typed as a (reducible or
irreducible) header iff some vertex other than `h` reaches `h` inside `T(h)`. -/
theorem header_typ_iff {G : Flow} {O done R' : List Nat} {h : Nat}
    (good : G.Good) (memO : ∀ v, v ∈ O ↔ v ∈ G.verts)
    (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) (eq : O = done ++ h :: R') :
    ((collapse G O).typ h = .reducible ∨ (collapse G O).typ h = .irreducible) ↔
      ∃ u, u ≠ h ∧ G.anc h u = true ∧ ReachIn G h u h := by
  have c : Ctx G O done h R' := ⟨good, memO, eq, sort⟩
  have split : collapse G O =
      R'.foldl (step G) (step G (done.foldl (step G) CState.init) h) := by
    subst eq; unfold collapse; rw [List.foldl_append]; rfl
  obtain ⟨t, _⟩ := foldl_typ_ent G R' (step G (done.foldl (step G) CState.init) h) h c.h_not_rest
  have typEq : (collapse G O).typ h = (step G (done.foldl (step G) CState.init) h).typ h := by
    rw [split]; exact t
  have s0 : Stage G O CState.init (done ++ h :: R') := by rw [← eq]; exact stage_init G O
  have S0 := (stage_prefix good memO sort done [] (h :: R') CState.init (by simpa using eq) s0)
  rw [typEq, step_typ_header_iff]
  exact header_iff_return c S0

/-- A non-trivial return set exists iff there is a non-self back edge into `h`. -/
theorem return_iff_back_edge (G : Flow) (h : Nat) :
    (∃ u, u ≠ h ∧ G.anc h u = true ∧ ReachIn G h u h) ↔
      ∃ v, G.edge v h = true ∧ v ≠ h ∧ G.anc h v = true := by
  constructor
  · rintro ⟨u, une, au, r⟩
    have claim : ∀ a z, ReachIn G h a z → z = h → a ≠ h →
        ∃ v, G.edge v h = true ∧ v ≠ h ∧ G.anc h v = true := by
      intro a z p
      induction p with
      | refl _ => intro hz ha; exact absurd hz ha
      | @step a b z ha e rest ih =>
        intro hz ah
        by_cases bh : b = h
        · rw [bh] at e; exact ⟨a, e, ah, ha⟩
        · exact ih hz bh
    exact claim u h r rfl une
  · rintro ⟨v, e, vne, av⟩
    exact ⟨v, vne, av, ReachIn.step av e (ReachIn.refl (anc_refl G h))⟩

theorem seeds_ne_iff (G : Flow) (st : CState) (h : Nat) :
    seeds G st h ≠ [] ↔ ∃ v, v ∈ G.verts ∧ G.back v h = true := by
  constructor
  · intro ne
    cases hs : seeds G st h with
    | nil => exact absurd hs ne
    | cons g gs =>
      have hg : g ∈ seeds G st h := by rw [hs]; simp
      simp only [seeds, List.mem_map, List.mem_filter] at hg
      obtain ⟨v, ⟨hv, hb⟩, _⟩ := hg
      exact ⟨v, hv, hb⟩
  · rintro ⟨v, hv, hb⟩ e
    have : st.rho v ∈ seeds G st h :=
      List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hv, hb⟩, rfl⟩
    rw [e] at this; cases this

theorem Chain.comparable {st : CState} {u a b : Nat} (p : Chain st u a) (q : Chain st u b) :
    Chain st a b ∨ Chain st b a := by
  induction p generalizing b with
  | refl _ => exact Or.inl q
  | step e r ih =>
    cases q with
    | refl _ => exact Or.inr (Chain.step e r)
    | step e' q' =>
      rw [e] at e'
      cases e'
      exact ih q'

/-- Header chains climb strictly: along a chain the ancestors get proper and the preorder
and finish times are strictly nested. -/
theorem chain_strict {G : Flow} {O : List Nat} {st : CState} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts)
    (hd : ∀ v p, st.hdr v = some p → G.anc p v = true ∧ p ≠ v)
    (hO : ∀ v p, st.hdr v = some p → p ∈ O) :
    ∀ {a b : Nat}, Chain st a b → a ∈ O → G.anc b a = true ∧
      (a ≠ b → G.pre b < G.pre a ∧ G.post a < G.post b) := by
  intro a b p
  induction p with
  | refl _ => intro _; exact ⟨anc_refl G _, fun e => absurd rfl e⟩
  | @step a p b e r ih =>
    intro aO
    obtain ⟨anc1, ne1⟩ := hd a p e
    have pO := hO a p e
    obtain ⟨anc2, st2⟩ := ih pO
    have aV := (memO a).mp aO
    have pV := (memO p).mp pO
    have strict1 : G.pre p < G.pre a ∧ G.post a < G.post p := by
      have ai := (G.anc_iff _ _).mp anc1
      have npre : G.pre p ≠ G.pre a := fun q => ne1 (good.preInj p pV a aV q)
      have npost : G.post a ≠ G.post p := fun q => ne1 (good.postInj a aV p pV q).symm
      omega
    refine ⟨anc_trans anc2 anc1, fun nab => ?_⟩
    by_cases pb : p = b
    · rw [← pb]; exact strict1
    · have h2 := st2 pb
      omega

/-- Laminarity and strict header chains (`irred:inline:laminarity`): after the full collapse,
immediate headers are proper ancestors, transitive member sets stay inside `T(h)` with strictly
nested intervals, any two header chains from one vertex are comparable (so the member sets form
a laminar family), and no chain cycles. -/
theorem collapse_laminar {G : Flow} {O : List Nat} (good : G.Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ G.verts) (sort : O.Pairwise (fun a b => G.pre b < G.pre a)) :
    (∀ v p, (collapse G O).hdr v = some p → G.anc p v = true ∧ p ≠ v ∧ p ∈ O) ∧
    (∀ u h, u ∈ O → Chain (collapse G O) u h →
      G.anc h u = true ∧ (u ≠ h → G.pre h < G.pre u ∧ G.post u < G.post h)) ∧
    (∀ u a b, Chain (collapse G O) u a → Chain (collapse G O) u b →
      Chain (collapse G O) a b ∨ Chain (collapse G O) b a) ∧
    (∀ h₁ h₂, (∀ u, Chain (collapse G O) u h₁ → ¬ Chain (collapse G O) u h₂) ∨
      (∀ u, Chain (collapse G O) u h₁ → Chain (collapse G O) u h₂) ∨
      (∀ u, Chain (collapse G O) u h₂ → Chain (collapse G O) u h₁)) ∧
    (∀ u h, u ∈ O → Chain (collapse G O) u h → Chain (collapse G O) h u → u = h) := by
  have fin := (hstage_prefix good memO sort O [] [] CState.init (by simp)
    (by simpa using stage_init G O) (by simpa using hstage_init G O)).2
  have hd := fin.hdrAnc
  have hO : ∀ v p, (collapse G O).hdr v = some p → p ∈ O := fun v p e => (fin.hdrDone v p e).1
  have strict := fun {a b : Nat} (c : Chain (collapse G O) a b) (aO : a ∈ O) =>
    chain_strict good memO hd hO c aO
  refine ⟨fun v p e => ⟨(hd v p e).1, (hd v p e).2, hO v p e⟩, ?_, ?_, ?_, ?_⟩
  · intro u h uO c; exact strict c uO
  · intro u a b c1 c2; exact Chain.comparable c1 c2
  · intro h₁ h₂
    by_cases disjoint : ∀ u, Chain (collapse G O) u h₁ → ¬ Chain (collapse G O) u h₂
    · exact Or.inl disjoint
    · have ex : ∃ u, Chain (collapse G O) u h₁ ∧ Chain (collapse G O) u h₂ := by
        apply Classical.byContradiction
        intro no
        exact disjoint fun u c1 c2 => no ⟨u, c1, c2⟩
      obtain ⟨u, c1, c2⟩ := ex
      rcases Chain.comparable c1 c2 with q | q
      · exact Or.inr (Or.inl fun v cv => cv.trans q)
      · exact Or.inr (Or.inr fun v cv => cv.trans q)
  · intro u h uO c1 c2
    have chainO : ∀ {a b : Nat}, Chain (collapse G O) a b → a ∈ O → b ∈ O := by
      intro a b c
      induction c with
      | refl _ => exact id
      | step e r ih => exact fun _ => ih (hO _ _ e)
    by_cases e : u = h
    · exact e
    · have h1 := (strict c1 uO).2 e
      have h2 := (strict c2 (chainO c1 uO)).2 (fun q => e q.symm)
      omega

end LNF.Irreducible
