module

import LNF.Irreducible.R1Coverage
public import LNF.Irreducible.Straddle
import LNF.Irreducible.ChainSink

public section

/-! Deletion-side Phase-1 coverage, case analysis (`irred:thm:covdel`).

For a tree-edge deletion `(x, y)` with repair locus `top = nca_{J'}(x, y)` (possibly the virtual
root), D3 and D6, a stage `h` that is not an ancestor-or-self of `top` and whose value differs is
collected by a symptom of the deletion-side Phase 1 on a *scanned* vertex (an orphan, or a stage in
the record domain, inside `T'(top)`), or the configuration is the pure new seed.  As on the
insertion side the collected set omits symptom A2. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Contract for the deletion-side coverage theorem. -/
structure DelCtx (C C' : NConf Nat) (K : CState) (O : List Nat) (x y : Nat)
    (top : Option Nat) : Prop where
  upd : DelUpdate C C' x y
  topN : NcaO C'.jungle top x y
  d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u)
  edgeO : ∀ a b, C.edge a b → a ∈ O ∧ b ∈ O
  hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O
  tb : ∀ h u, h ∈ O → u ∈ O → (Chain K u h ↔ LocalBody C.edge (C.jungle.Anc h) h u)
  hent : ∀ h ∈ O, ∀ w u, Records C.edge (C.jungle.Anc h) h w u → K.ent h ≠ []

/-- The deletion-side Phase-1 scan: orphans and record-domain stages inside `T'(top)`. -/
@[expose] def ScanD (C C' : NConf Nat) (K : CState) (top : Option Nat) (y k : Nat) : Prop :=
  AncO C'.jungle top (some k) ∧ (C.jungle.Anc y k ∨ K.ent k ≠ [])

/-- Phase 1 (deletion side) collects `h`. -/
@[expose] def CollectedD (C C' : NConf Nat) (K : CState) (top : Option Nat) (y h : Nat) : Prop :=
  ∃ k, ScanD C C' K top y k ∧
    ((∃ w v, Records C.edge (C.jungle.Anc k) k w v ∧ C'.jungle.Anc k w ∧ (h = k ∨ h = w)) ∨
     (∃ p, K.hdr k = some p ∧ ¬ C'.jungle.Anc p k ∧ ∃ c, NcaO C'.jungle c k p ∧
        ((C'.jungle.Anc h k ∧ AncO C'.jungle c (some h)) ∨
         (C'.jungle.Anc h p ∧ AncO C'.jungle c (some h)))))

section
variable {C C' : NConf Nat} {K : CState} {O : List Nat} {x y : Nat}
  {top : Option Nat}

theorem DelUpdate.x_not_orphan (U : DelUpdate C C' x y) : ¬ C.jungle.Anc y x := by
  intro a
  have p := (ancestor_iff_interval' C.jungle y x).mp a
  have s := C.jungle.parent_strict y
  rw [U.tree] at s
  have := p.1
  omega

/-- The edge `(x, y)` is not a tree edge afterwards. -/
theorem DelUpdate.y_moved (U : DelUpdate C C' x y) : C'.jungle.parent y ≠ C.jungle.parent y := by
  intro e
  rw [U.tree] at e
  have := C'.real_tree_edges x y e
  have r := (U.edge' x y).mp this
  exact r.2 ⟨rfl, rfl⟩

/-- Every orphan lies in `T'(top)` (D6). -/
theorem DelCtx.orph_scanned (R : DelCtx C C' K O x y top) {k : Nat} (yk : C.jungle.Anc y k) :
    AncO C'.jungle top (some k) := by
  induction yk with
  | refl => exact R.d6 y R.upd.y_moved
  | @tail b c yb e ih =>
    have e0 : C.jungle.parent c = some b := e
    by_cases same : C'.jungle.parent c = C.jungle.parent c
    · have e1 : C'.jungle.parent c = some b := by rw [same]; exact e0
      exact ancO_trans ih (ancO_some.mpr (Reach.tail Reach.refl e1))
    · exact R.d6 c same

/-- A member of `T(h)` that leaves `T'(h)` is an orphan. -/
theorem DelUpdate.leaver_orphan (U : DelUpdate C C' x y) {h u : Nat} (hu : C.jungle.Anc h u)
    (nu : ¬ C'.jungle.Anc h u) : C.jungle.Anc y u := by
  refine Classical.byContradiction fun ny => nu ((U.anc_nonorphan ny).mpr hu)

theorem dbody_mem_O (R : DelCtx C C' K O x y top) {h v : Nat}
    (lb : LocalBody C.edge (C.jungle.Anc h) h v) (hO : h ∈ O) : v ∈ O := by
  by_cases e : v = h
  · rw [e]; exact hO
  · have key : ∀ b, Reach (inside C.edge (C.jungle.Anc h)) v b → b ≠ v → v ∈ O := by
      intro b r
      induction r with
      | refl => intro ne; exact absurd rfl ne
      | @tail b' b rb e2 ih =>
        intro _
        by_cases bv : b' = v
        · rw [← bv]; exact (R.edgeO _ _ e2.2.2).1
        · exact ih bv
    by_cases hv : h = v
    · exact absurd hv.symm e
    · exact key h lb.2 hv

/-- Chain walk: a broken header link inside the chain collects `h`. -/
theorem chain_collectedD (R : DelCtx C C' K O x y top) {u h : Nat} (ch : Chain K u h) :
    h ∈ O → u ∈ O → ¬ C'.jungle.Anc h u → CollectedD C C' K top y h := by
  induction ch with
  | refl _ => intro _ _ nu; exact absurd (ancestor_refl' C'.jungle _) nu
  | @step u p h e rest ih =>
    intro hO uO nu
    obtain ⟨_, _, pO⟩ := R.hdrAnc u p e
    by_cases hp : C'.jungle.Anc h p
    · have chu : Chain K u h := Chain.step e rest
      have lbu := (R.tb h u hO uO).mp chu
      have yu : C.jungle.Anc y u := R.upd.leaver_orphan lbu.1 nu
      have npu : ¬ C'.jungle.Anc p u := fun pu => nu (ancestor_trans' hp pu)
      obtain ⟨c, nca⟩ := nca_existsO C'.jungle u p
      have ch_h : AncO C'.jungle c (some h) := by
        rcases ancO_comparable C'.jungle nca.2.1 (ancO_some.mpr hp) with ch | hc
        · exact ch
        · exact absurd (ancO_some.mp (ancO_trans hc nca.1)) nu
      exact ⟨u, ⟨R.orph_scanned yu, Or.inl yu⟩, Or.inr ⟨p, e, npu, c, nca, Or.inr ⟨hp, ch_h⟩⟩⟩
    · exact ih hO pO hp

/-- Case (i) is collected. -/
theorem case1_collectedD (R : DelCtx C C' K O x y top) {h : Nat} (hO : h ∈ O)
    (c1 : Case1 C C' h) : CollectedD C C' K top y h := by
  obtain ⟨v, lb, _, nv⟩ := c1
  have vO := dbody_mem_O R lb hO
  exact chain_collectedD R ((R.tb h v hO vO).mpr lb) hO vO nv

/-- A body member that leaves the body, at an orphan stage, forces a transitive member outside
`T'(h)`. -/
theorem shrink_orphan (U : DelUpdate C C' x y) {h v : Nat} (oh : C.jungle.Anc y h)
    (lb : LocalBody C.edge (C.jungle.Anc h) h v) (nlb : ¬ LocalBody C'.edge (C'.jungle.Anc h) h v) :
    ∃ v', LocalBody C.edge (C.jungle.Anc h) h v' ∧ v' ≠ h ∧ ¬ C'.jungle.Anc h v' := by
  refine Classical.byContradiction fun none => ?_
  have all : ∀ v', LocalBody C.edge (C.jungle.Anc h) h v' → C'.jungle.Anc h v' := by
    intro v' lb'
    by_cases e : v' = h
    · rw [e]; exact ancestor_refl' C'.jungle h
    · exact Classical.byContradiction fun nv => none ⟨v', lb', e, nv⟩
  have claim : ∀ b, Reach (inside C.edge (C.jungle.Anc h)) v b →
      LocalBody C.edge (C.jungle.Anc h) h b →
      Reach (inside C'.edge (C'.jungle.Anc h)) v b := by
    intro b rb
    induction rb with
    | refl => intro _; exact Reach.refl
    | @tail b' b rb' e ih =>
      intro lbb
      have lb' : LocalBody C.edge (C.jungle.Anc h) h b' :=
        ⟨e.1, reach_trans (Reach.tail Reach.refl e) lbb.2⟩
      have ne : ¬ (b' = x ∧ b = y) := by
        rintro ⟨rfl, _⟩
        exact U.x_not_orphan (ancestor_trans' oh e.1)
      exact Reach.tail (ih lb') ⟨all b' lb', all b lbb, (U.edge' b' b).mpr ⟨e.2.2, ne⟩⟩
  exact nlb ⟨all v lb, claim h lb.2 ⟨ancestor_refl' C.jungle h, Reach.refl⟩⟩

/-- The same at an ancestor-or-self of `x` strictly below `top`. -/
theorem shrink_anc (R : DelCtx C C' K O x y top) {h v : Nat} (hx : C.jungle.Anc h x)
    (ntop : ¬ AncO C'.jungle (some h) top)
    (lb : LocalBody C.edge (C.jungle.Anc h) h v) (nlb : ¬ LocalBody C'.edge (C'.jungle.Anc h) h v) :
    ∃ v', LocalBody C.edge (C.jungle.Anc h) h v' ∧ v' ≠ h ∧ ¬ C'.jungle.Anc h v' := by
  refine Classical.byContradiction fun none => ?_
  have all : ∀ v', LocalBody C.edge (C.jungle.Anc h) h v' → C'.jungle.Anc h v' := by
    intro v' lb'
    by_cases e : v' = h
    · rw [e]; exact ancestor_refl' C'.jungle h
    · exact Classical.byContradiction fun nv => none ⟨v', lb', e, nv⟩
  have hx' : C'.jungle.Anc h x := (R.upd.anc_nonorphan R.upd.x_not_orphan).mpr hx
  have claim : ∀ b, Reach (inside C.edge (C.jungle.Anc h)) v b →
      LocalBody C.edge (C.jungle.Anc h) h b →
      Reach (inside C'.edge (C'.jungle.Anc h)) v b := by
    intro b rb
    induction rb with
    | refl => intro _; exact Reach.refl
    | @tail b' b rb' e ih =>
      intro lbb
      have lb' : LocalBody C.edge (C.jungle.Anc h) h b' :=
        ⟨e.1, reach_trans (Reach.tail Reach.refl e) lbb.2⟩
      have ne : ¬ (b' = x ∧ b = y) := by
        rintro ⟨rfl, rfl⟩
        exact ntop (R.topN.2.2 (some h) (ancO_some.mpr hx') (ancO_some.mpr (all b lbb)))
      exact Reach.tail (ih lb') ⟨all b' lb', all b lbb, (R.upd.edge' b' b).mpr ⟨e.2.2, ne⟩⟩
  exact nlb ⟨all v lb, claim h lb.2 ⟨ancestor_refl' C.jungle h, Reach.refl⟩⟩

/-- Growth of the body: a crossing edge from outside the old body into it. -/
theorem grow_path {h w : Nat}
    (lb : LocalBody C'.edge (C'.jungle.Anc h) h w) (nlb : ¬ LocalBody C.edge (C.jungle.Anc h) h w) :
    ∃ a b, ¬ LocalBody C.edge (C.jungle.Anc h) h a ∧ LocalBody C.edge (C.jungle.Anc h) h b ∧
      inside C'.edge (C'.jungle.Anc h) a b ∧ Reach (inside C'.edge (C'.jungle.Anc h)) b h := by
  have main : ∀ t, Reach (inside C'.edge (C'.jungle.Anc h)) w t →
      Reach (inside C'.edge (C'.jungle.Anc h)) t h →
      LocalBody C.edge (C.jungle.Anc h) h t →
      ∃ a b, ¬ LocalBody C.edge (C.jungle.Anc h) h a ∧ LocalBody C.edge (C.jungle.Anc h) h b ∧
        inside C'.edge (C'.jungle.Anc h) a b ∧ Reach (inside C'.edge (C'.jungle.Anc h)) b h := by
    intro t r
    induction r with
    | refl => intro _ lt; exact absurd lt nlb
    | @tail z t' rz e ih =>
      intro th lt
      by_cases lz : LocalBody C.edge (C.jungle.Anc h) h z
      · exact ih (reach_trans (Reach.tail Reach.refl e) th) lz
      · exact ⟨z, t', lz, lt, e, th⟩
  exact main h lb.2 Reach.refl ⟨ancestor_refl' C.jungle h, Reach.refl⟩

/-- Shared skeleton of the case analysis: `hsh` turns a lost body member into case (i), `hscan`
says the stage is scanned wherever it has a pre-state record, and `hxy` excludes the deleted edge
as a record. -/
theorem cov_core (R : DelCtx C C' K O x y top) {h : Nat} (hO : h ∈ O)
    (hsh : ∀ v, LocalBody C.edge (C.jungle.Anc h) h v →
      ¬ LocalBody C'.edge (C'.jungle.Anc h) h v → Case1 C C' h)
    (hscan : (∃ w u, Records C.edge (C.jungle.Anc h) h w u) → ScanD C C' K top y h)
    (hxy : ¬ Records C.edge (C.jungle.Anc h) h x y) (d : Differs C C' h) :
    CollectedD C C' K top y h ∨ PureSeed C C' h := by
  have U := R.upd
  have grow : ∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w →
      ¬ LocalBody C.edge (C.jungle.Anc h) h w → CollectedD C C' K top y h ∨ PureSeed C C' h := by
    intro w lb nlb
    obtain ⟨a, b, na, lbb, ins, rb⟩ := grow_path lb nlb
    have e0 : C.edge a b := ((U.edge' a b).mp ins.2.2).1
    by_cases bh : b = h
    · right
      subst bh
      exact ⟨a, e0, ins.1, fun pa0 => na ⟨pa0, Reach.tail Reach.refl ⟨pa0, lbb.1, e0⟩⟩⟩
    · left
      have nA : ¬ C.jungle.Anc h a := fun pa0 =>
        na ⟨pa0, reach_trans (Reach.tail Reach.refl ⟨pa0, lbb.1, e0⟩) lbb.2⟩
      have rc : Records C.edge (C.jungle.Anc h) h a b := ⟨lbb, bh, e0, nA⟩
      exact ⟨h, hscan ⟨a, b, rc⟩, Or.inl ⟨a, b, rc, ins.1, Or.inl rfl⟩⟩
  have hh : C'.jungle.Anc h h := ancestor_refl' C'.jungle h
  rcases d with ⟨v, nv⟩ | ⟨w, u, nr⟩
  · by_cases l : LocalBody C.edge (C.jungle.Anc h) h v
    · have l' : ¬ LocalBody C'.edge (C'.jungle.Anc h) h v := fun l' => nv ⟨fun _ => l', fun _ => l⟩
      exact Or.inl (case1_collectedD R hO (hsh v l l'))
    · have l' : LocalBody C'.edge (C'.jungle.Anc h) h v := by
        refine Classical.byContradiction fun l' => nv ⟨fun q => absurd q l, fun q => absurd q l'⟩
      exact grow v l' l
  · by_cases r : Records C.edge (C.jungle.Anc h) h w u
    · have r' : ¬ Records C'.edge (C'.jungle.Anc h) h w u := fun r' => nr ⟨fun _ => r', fun _ => r⟩
      by_cases pw : C'.jungle.Anc h w
      · exact Or.inl ⟨h, hscan ⟨w, u, r⟩, Or.inl ⟨w, u, r, pw, Or.inl rfl⟩⟩
      · have e' : C'.edge w u := (U.edge' w u).mpr ⟨r.2.2.1, fun p => by
          obtain ⟨rfl, rfl⟩ := p; exact hxy r⟩
        have lbu : ¬ LocalBody C'.edge (C'.jungle.Anc h) h u := fun l' => r' ⟨l', r.2.1, e', pw⟩
        exact Or.inl (case1_collectedD R hO (hsh u r.1 lbu))
    · have r' : Records C'.edge (C'.jungle.Anc h) h w u := by
        refine Classical.byContradiction fun r' => nr ⟨fun q => absurd q r, fun q => absurd q r'⟩
      obtain ⟨lbu', une, e', npw⟩ := r'
      have e0 : C.edge w u := ((U.edge' w u).mp e').1
      by_cases lbu : LocalBody C.edge (C.jungle.Anc h) h u
      · by_cases pw0 : C.jungle.Anc h w
        · have lw : LocalBody C.edge (C.jungle.Anc h) h w :=
            ⟨pw0, reach_trans (Reach.tail Reach.refl ⟨pw0, lbu.1, e0⟩) lbu.2⟩
          have wh : w ≠ h := fun q => npw (q ▸ hh)
          exact Or.inl (case1_collectedD R hO ⟨w, lw, wh, npw⟩)
        · exact absurd ⟨lbu, une, e0, pw0⟩ r
      · exact grow u lbu' lbu

/-- Deletion-side Phase-1 coverage, case analysis: a stage that is not an ancestor-or-self of
`top` and whose value differs is collected, or is the pure new seed. -/
theorem covdel_cases (R : DelCtx C C' K O x y top) {h : Nat} (hO : h ∈ O)
    (ntop : ¬ AncO C'.jungle (some h) top) (d : Differs C C' h) :
    CollectedD C C' K top y h ∨ PureSeed C C' h := by
  have U := R.upd
  by_cases oh : C.jungle.Anc y h
  · refine cov_core R hO (fun v lb nlb => shrink_orphan U oh lb nlb)
      (fun _ => ⟨R.orph_scanned oh, Or.inl oh⟩) ?_ d
    rintro ⟨lb, une, _, _⟩
    exact une (ancestor_antisymm' oh lb.1)
  · by_cases hx : C.jungle.Anc h x
    · refine cov_core R hO (fun v lb nlb => shrink_anc R hx ntop lb nlb) ?_ ?_ d
      · rintro ⟨w, u, r⟩
        have hx' : C'.jungle.Anc h x := (U.anc_nonorphan U.x_not_orphan).mpr hx
        refine ⟨?_, Or.inr (R.hent h hO w u r)⟩
        rcases ancO_comparable C'.jungle (a := top) (b := some h) (v := some x) R.topN.1
            (ancO_some.mpr hx') with c | c
        · exact c
        · exact absurd c ntop
      · rintro ⟨_, _, _, npw⟩
        exact npw hx
    · exfalso
      obtain ⟨body, recs⟩ := U.stage_unchanged h oh hx
      rcases d with ⟨v, nv⟩ | ⟨w, u, nr⟩
      · exact nv ⟨fun q => (body v).mpr q, fun q => (body v).mp q⟩
      · exact nr ⟨fun q => (recs w u).mpr q, fun q => (recs w u).mp q⟩

/-- Chain elements are tree ancestors. -/
theorem DelCtx.chain_anc (R : DelCtx C C' K O x y top) {u h : Nat} (ch : Chain K u h) :
    C.jungle.Anc h u := by
  induction ch with
  | refl _ => exact ancestor_refl' C.jungle _
  | step e _ ih => exact ancestor_trans' ih (R.hdrAnc _ _ e).1

theorem DelCtx.chainO (R : DelCtx C C' K O x y top) {u h : Nat} (hO : u ∈ O) (ch : Chain K u h) :
    h ∈ O := by
  induction ch with
  | refl _ => exact hO
  | step e _ ih => exact ih (R.hdrAnc _ _ e).2.2

/-- Straddle (a) with scannedness required only on the chain segment up to the sink. -/
theorem straddle_a' {J : NJungle Nat} {Sc : Nat → Prop} {K : CState} {h : Nat} {u z : Nat}
    (ch : Chain K u z) (zin : J.Anc h z) (zne : z ≠ h) (start : u = h ∨ ¬ J.Anc h u)
    (scanned : ∀ q, Chain K u q → Chain K q z → (q = h ∨ ¬ J.Anc h q) → Sc q) :
    BreakCollected J Sc K h := by
  induction ch with
  | refl _ => rcases start with e | n
              · exact absurd e zne
              · exact absurd zin n
  | @step u p z e rest ih =>
    by_cases pin : J.Anc h p ∧ p ≠ h
    · rcases start with rfl | nu
      · have broken : ¬ J.Anc p u := fun pu => pin.2 (ancestor_antisymm' pin.1 pu).symm
        obtain ⟨c, nca⟩ := nca_existsO J u p
        exact ⟨u, p, scanned u (Chain.refl u) (Chain.step e rest) (Or.inl rfl), e, broken, c, nca,
          Or.inl ⟨ancestor_refl' J u, nca.1⟩⟩
      · exact straddle_c nu e pin.1 (scanned u (Chain.refl u) (Chain.step e rest) (Or.inr nu))
    · refine ih zin zne ?_ (fun q cq cz hq => scanned q (Chain.step e cq) cz hq)
      by_cases ph : p = h
      · exact Or.inl ph
      · right
        exact fun a => pin ⟨a, ph⟩

/-- Deletion-side Phase-1 coverage (`thm:covdel`, collection half): a stage that is not an
ancestor-or-self of `top` and whose value differs is collected by Phase 1.  The pure new seed is
excluded by chain-sink forcedness and the straddle walk over the (orphan) chain segment. -/
theorem covdel (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (R : DelCtx C C' (collapse (Flow.ofConfiguration C verts) O) O x y top) {h : Nat} (hO : h ∈ O)
    (ntop : ¬ AncO C'.jungle (some h) top) (d : Differs C C' h) :
    CollectedD C C' (collapse (Flow.ofConfiguration C verts) O) top y h := by
  rcases covdel_cases R hO ntop d with c | ⟨a, ea, pa, npa⟩
  · exact c
  · have U := R.upd
    -- the seed edge survives: its source is not `x` with target `y`
    have ed' : C'.edge a h := by
      refine (U.edge' a h).mpr ⟨ea, ?_⟩
      intro p
      rw [p.1, p.2] at pa
      exact U.x_not_orphan ((U.anc_nonorphan U.x_not_orphan).mp pa)
    have lbA : LocalBody C'.edge (C'.jungle.Anc h) h a :=
      ⟨pa, Reach.tail Reach.refl ⟨pa, ancestor_refl' C'.jungle h, ed'⟩⟩
    have nlbA : ¬ LocalBody C.edge (C.jungle.Anc h) h a := fun l => npa l.1
    obtain ⟨c, cne, chc, lbc, nlbc⟩ := chain_sink_forced C C' verts edgeIn parentIn memO sort x y h hO
      (Or.inr U.edge') lbA nlbA
    have cO : c ∈ O := R.chainO hO chc
    have corph : C.jungle.Anc y c := by
      refine Classical.byContradiction fun ny => ?_
      have : C.jungle.Anc h c := (U.anc_nonorphan ny).mp lbc.1
      exact cne (ancestor_antisymm' (R.chain_anc chc) this)
    have hscan : ∀ q, Chain (collapse (Flow.ofConfiguration C verts) O) h q →
        Chain (collapse (Flow.ofConfiguration C verts) O) q c → (q = h ∨ ¬ C'.jungle.Anc h q) →
        ScanD C C' (collapse (Flow.ofConfiguration C verts) O) top y q := by
      intro q hq qc _
      have yq : C.jungle.Anc y q := ancestor_trans' corph (R.chain_anc qc)
      exact ⟨R.orph_scanned yq, Or.inl yq⟩
    have bc := straddle_a' (J := C'.jungle) (h := h) chc lbc.1 cne (Or.inl rfl) hscan
    obtain ⟨k, p, sk, hk, nb, cc, nca, rest⟩ := bc
    exact ⟨k, sk, Or.inr ⟨p, hk, nb, cc, nca, rest⟩⟩

/-- Scan completeness, deletion side: a vertex whose ancestor set changes is an orphan lying in
`T'(top)`, hence scanned; in particular a pre-state header link that lost tree ancestry sits at a
scanned vertex. -/
theorem DelCtx.scancomp (R : DelCtx C C' K O x y top) {v : Nat}
    (diff : ∃ q, ¬ (C'.jungle.Anc q v ↔ C.jungle.Anc q v)) : ScanD C C' K top y v := by
  have yv : C.jungle.Anc y v := by
    refine Classical.byContradiction fun ny => ?_
    obtain ⟨q, nq⟩ := diff
    exact nq (R.upd.anc_nonorphan ny)
  exact ⟨R.orph_scanned yv, Or.inl yv⟩

theorem DelCtx.broken_scanned (R : DelCtx C C' K O x y top) {v p : Nat}
    (pre : C.jungle.Anc p v) (broken : ¬ C'.jungle.Anc p v) : ScanD C C' K top y v :=
  R.scancomp ⟨p, fun i => broken (i.mpr pre)⟩

end

end LNF.Irreducible
