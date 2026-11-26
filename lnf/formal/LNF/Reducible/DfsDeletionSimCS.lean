module

public import LNF.Reducible.DfsDeletionSimGraph
import LNF.Reducible.DfsDeletionStack

public section

/-! The call spec CS (`DFS_DELETION_PROOF.md` 5.8), by induction on the fuel with an inner induction on the
    loop budget, relative to KEY (5.6), which is stated here as `KeyHyp → KeyOut` and proved in
    `DfsDeletionSimKey`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

theorem dloopF_none (c : Cfg W) (rec : W → DS W → DS W) (u : W) (g : Bool) (k i : Nat) (s : DS W)
    (h : (frameKids c g u s)[i]? = none) : dloopF c rec u g (k + 1) i s = s := by
  conv => lhs; unfold dloopF
  rw [h]

theorem dloopF_skip (c : Cfg W) (rec : W → DS W → DS W) (u : W) (g : Bool) (k i : Nat) (s : DS W) (v : W)
    (h : (frameKids c g u s)[i]? = some v) (hc : childOK s g v = false) :
    dloopF c rec u g (k + 1) i s = dloopF c rec u g k (i + 1) s := by
  conv => lhs; unfold dloopF
  rw [h]; simp [hc]

theorem dloopF_call (c : Cfg W) (rec : W → DS W → DS W) (u : W) (g : Bool) (k i : Nat) (s : DS W) (v : W)
    (h : (frameKids c g u s)[i]? = some v) (hc : childOK s g v = true) :
    dloopF c rec u g (k + 1) i s = dloopF c rec u g k (i + 1) (dCheck c v (rec v (childPre c g u v s))) := by
  conv => lhs; unfold dloopF
  rw [h]; simp [hc]

omit [DecidableEq W] in
theorem RC_refl (s : DS W) : RC I s s := fun R h => ⟨R, h, Nat.le_refl _, Nat.le_refl _⟩

omit [DecidableEq W] in
theorem RC_trans {s1 s2 s3 : DS W} (h1 : RC I s1 s2) (h2 : RC I s2 s3) : RC I s1 s3 := by
  intro R h
  obtain ⟨R1, e1, a1, b1⟩ := h1 R h
  obtain ⟨R2, e2, a2, b2⟩ := h2 R1 e1
  exact ⟨R2, e2, Nat.le_trans a2 a1, Nat.le_trans b1 b2⟩

omit [DecidableEq W] in
theorem RC_of_eq {s s' : DS W} (h : s'.r = s.r) : RC I s s' := fun R e => ⟨R, h.trans e, Nat.le_refl _, Nat.le_refl _⟩

/-- KEY's hypotheses: GI, `vc ≠ {}`, nothing pending, and either the initial state (`ts = c0`, no trigger)
    or right after the block of the trigger `tp` -/
@[expose] def KeyHyp (T : Tgt c I) (s : DS W) : Prop :=
  GI T s ∧ s.vc ≠ [] ∧ s.ci1 = none ∧ (∀ t, s.trig = some t → t ∉ s.vc) ∧
  ((s.trig = none ∧ s.ts = I.a c.y) ∨ (∃ tp, s.trig = some tp ∧ s.ts = T.q tp + 1))

/-- KEY's conclusion: GI with W's next block root pending, the clock untouched, `r` set and climbing -/
@[expose] def KeyOut (T : Tgt c I) (s s2 : DS W) : Prop :=
  GI T s2 ∧ (∃ t, s2.trig = some t ∧ t ∈ s2.vc) ∧ s2.ts = s.ts ∧ s2.ci1 = s.ci1 ∧ s2.vc = s.vc ∧
  (∃ R', s2.r = some R') ∧ RC I s s2

section
variable (T : Tgt c I)

/-- `dCheck` after a block root `v` returned to its `P`-parent `u` -/
theorem dCheck_BR (hkey : ∀ s, KeyHyp T s → KeyOut T s (locateNext c s)) (u v : W) (hu : inCW I u = false)
    (hvK : v ∈ T.kids u) (hv : inCW I v = true) (s1 : DS W) (H1 : GI T s1) (hts : s1.ts = T.q v + 1)
    (hci : s1.ci1 = none) (htr : s1.trig = some v) :
    GI T (dCheck c v s1) ∧ TrigOK T (dCheck c v s1) ∧ (dCheck c v s1).ts = s1.ts ∧
      (((dCheck c v s1).ci1 = none ∧ (dCheck c v s1).ts ≤ T.c1) ∨
        ((dCheck c v s1).ci1 = some T.c1 ∧ T.q v = T.c1)) ∧ RC I s1 (dCheck c v s1) := by
  have hpar : inCW I (T.par v) = false := by rw [T.par_of_kid u v hvK]; exact hu
  by_cases hvc : s1.vc = []
  · obtain ⟨H2, hok2, hts2, hci2, hq, _, hr⟩ := dCheck_freeze T s1 H1 v hv hpar hts htr hvc
    exact ⟨H2, hok2, hts2, Or.inr ⟨hci2, hq⟩, RC_of_eq hr⟩
  · have e : dCheck c v s1 = locateNext c s1 := by unfold dCheck; simp [htr, hvc]
    have hvv : v ∉ s1.vc := fun m => by have := ((H1.vc v).mp m).2; have := T.p_lt_q v; omega
    have hk : KeyHyp T s1 := ⟨H1, hvc, hci, fun t ht => by rw [htr] at ht; rw [← Option.some.inj ht]; exact hvv,
      Or.inr ⟨v, htr, hts⟩⟩
    obtain ⟨H2, ⟨t, ht, htv⟩, hts2, hci2, hvc2, _, hrc⟩ := hkey s1 hk
    rw [e]
    refine ⟨H2, fun _ _ => ⟨t, ht, htv⟩, hts2, Or.inl ⟨by rw [hci2]; exact hci, ?_⟩, hrc⟩
    obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ hvc
    have h := (H1.vc z).mp hz
    have := C_le_c1 T z h.1
    omega

/-- the tree-frame loop -/
theorem tree_loop (hkey : ∀ s, KeyHyp T s → KeyOut T s (locateNext c s)) (n : Nat)
    (IH : ∀ v s, T.q v - T.p v < n → GI T s → CPre T v s → CPost T v s (dvisit c n v s))
    (u : W) (hu : inCW I u = false) (hn : T.q u - T.p u ≤ n) :
    ∀ k i s, LIT T u i s → (T.kids u).length < k + i →
      ∃ i', LIT T u i' (dloopF c (dvisit c n) u false k i s) ∧
        (kidsOf c (dloopF c (dvisit c n) u false k i s).tr u)[i']? = none ∧
        RC I s (dloopF c (dvisit c n) u false k i s) := by
  intro k
  induction k with
  | zero =>
    intro i s hL hb
    refine ⟨i, hL, ?_, RC_refl s⟩
    show (kidsOf c s.tr u)[i]? = none
    apply List.getElem?_eq_none_iff.mpr
    rw [hL.1.plist u hu]
    have := List.length_filter_le (plFilt T s) (T.kids u)
    omega
  | succ k ih =>
    intro i s hL hb
    have hfk : frameKids c false u s = kidsOf c s.tr u := by simp [frameKids]
    cases hg : (kidsOf c s.tr u)[i]? with
    | none =>
      rw [dloopF_none c _ u false k i s (by rw [hfk]; exact hg)]
      exact ⟨i, hL, hg, RC_refl s⟩
    | some v =>
      have hg' : (frameKids c false u s)[i]? = some v := by rw [hfk]; exact hg
      by_cases hf : T.q v < s.ts
      · obtain ⟨hc, hL'⟩ := treeA T u i s hL v hg hf
        rw [dloopF_skip c _ u false k i s v hg' hc]
        exact ih (i + 1) s hL' (by omega)
      by_cases hci : s.ci1 = some T.c1
      · obtain ⟨hc, hL'⟩ := treeB T u i s hL v hg hci
        rw [dloopF_skip c _ u false k i s v hg' hc]
        exact ih (i + 1) s hL' (by omega)
      have hci' : s.ci1 = none := by
        rcases hL.1.ci1 with h | h
        · exact h
        · exact absurd h hci
      obtain ⟨hc, hpre, hvK, hpv, hts⟩ := treeC T u hu i s hL v hg hci' hf
      rw [dloopF_call c _ u false k i s v hg' hc]
      have hcp : childPre c false u v s = s := by simp [childPre]
      rw [hcp]
      have hkin := T.kid_in u v hvK
      have := T.p_lt_q u
      obtain ⟨H1, hq1, hq2, htr1, hok1, hrc1⟩ := IH v s (by omega) hL.1 hpre
      have key : ∃ s2, s2 = dCheck c v (dvisit c n v s) ∧ LIT T u (i + 1) s2 ∧ RC I s s2 := by
        by_cases hq : T.q v ≤ T.c1
        · obtain ⟨hts1, hci1⟩ := hq1 hq
          cases hC : inCW I v with
          | true =>
            have hpar : inCW I (T.par v) = false := by rw [T.par_of_kid u v hvK]; exact hu
            have hpeq : T.p v = s.ts := by
              rcases hpre.2.2.2 with ⟨h, _⟩ | ⟨h, _⟩
              · exact h
              · rw [hC] at h; exact absurd h (by simp)
            have htrig := (next_pending T s hL.1 hL.2.1 v hC hpar hpeq).1
            have htr : (dvisit c n v s).trig = some v := by rw [htr1 hC]; exact htrig
            obtain ⟨H2, hok2, hts2, hc2, hrc2⟩ :=
              dCheck_BR T hkey u v hu hvK hC (dvisit c n v s) H1 hts1 hci1 htr
            exact ⟨_, rfl, tree_after T u hu i s _ hL v hg hvK hpv hci' hf H2 hok2 (by rw [hts2]; exact hts1) hc2,
              RC_trans hrc1 hrc2⟩
          | false =>
            have hd := dCheck_P T (dvisit c n v s) H1 v hC
            have hok : TrigOK T (dvisit c n v s) :=
              hok1 (fun h => by rw [hC] at h; exact absurd h.1 (by simp))
            have hlt : T.q v < T.c1 := by
              obtain ⟨z, hz, hzq⟩ := T.c1_att
              have : T.q v ≠ T.q z := fun e => by rw [T.q_inj _ _ e, hz] at hC; exact absurd hC (by simp)
              omega
            refine ⟨_, rfl, ?_, by rw [hd]; exact hrc1⟩
            rw [hd]
            exact tree_after T u hu i s _ hL v hg hvK hpv hci' hf H1 hok hts1 (Or.inl ⟨hci1, by omega⟩)
        · have hq' : T.c1 < T.q v := by omega
          obtain ⟨hts1, hci1⟩ := hq2 hq'
          have hvP : inCW I v = false := by
            cases h : inCW I v with
            | false => rfl
            | true => have := (T.C_win v h).2; omega
          have hd := dCheck_P T (dvisit c n v s) H1 v hvP
          have hok : TrigOK T (dvisit c n v s) :=
            hok1 (fun h => by rw [hvP] at h; exact absurd h.1 (by simp))
          refine ⟨_, rfl, ?_, by rw [hd]; exact hrc1⟩
          rw [hd]
          exact tree_after_frozen T u hu i s _ hL v hg hvK hpv hts H1 hok hts1 hci1 hq'
      obtain ⟨s2, hs2, hL2, hrc2⟩ := key
      rw [← hs2]
      obtain ⟨i', h1, h2, h3⟩ := ih (i + 1) s2 hL2 (by omega)
      exact ⟨i', h1, h2, RC_trans hrc2 h3⟩

theorem pullD_trig (c : Cfg W) (u v : W) (s : DS W) : (pullD c u v s).trig = s.trig := by
  unfold pullD; split <;> rfl

theorem pullD_r (c : Cfg W) (u v : W) (s : DS W) : (pullD c u v s).r = s.r := by
  unfold pullD; split <;> rfl

/-- the graph-frame loop -/
theorem graph_loop (n : Nat)
    (IH : ∀ v s, T.q v - T.p v < n → GI T s → CPre T v s → CPost T v s (dvisit c n v s))
    (u : W) (hu : inCW I u = true) (hn : T.q u - T.p u ≤ n) (tg : Option W) :
    ∀ k i s, LIG T u tg i s → (c.gsucc u).length < k + i →
      ∃ i', LIG T u tg i' (dloopF c (dvisit c n) u true k i s) ∧ (c.gsucc u)[i']? = none ∧
        RC I s (dloopF c (dvisit c n) u true k i s) := by
  intro k
  induction k with
  | zero =>
    intro i s hL hb
    exact ⟨i, hL, List.getElem?_eq_none_iff.mpr (by omega), RC_refl s⟩
  | succ k ih =>
    intro i s hL hb
    have hfk : frameKids c true u s = c.gsucc u := by simp [frameKids]
    cases hg : (c.gsucc u)[i]? with
    | none =>
      rw [dloopF_none c _ u true k i s (by rw [hfk]; exact hg)]
      exact ⟨i, hL, hg, RC_refl s⟩
    | some v =>
      have hg' : (frameKids c true u s)[i]? = some v := by rw [hfk]; exact hg
      by_cases hin : inCW I v = true ∧ T.gp u i ≤ T.p v
      · obtain ⟨hc, hpre, hvK, hp, hgp, hvc⟩ := graph_pull T u tg i s hL hu v hg hin.1 hin.2
        rw [dloopF_call c _ u true k i s v hg' hc]
        have hcp : childPre c true u v s = pullD c u v s := by simp [childPre]
        rw [hcp]
        have hkin := T.kid_in u v hvK
        have := T.p_lt_q u
        have htg : ∀ t, s.trig = some t → t ∉ s.vc := fun t ht => hL.2.2.2.2.2 t (hL.2.2.2.2.1 ▸ ht)
        have Hp := GI_pull T s hL.1 u v hu hin.1 hvc htg
        obtain ⟨H1, hq1, _, htr1, _, hrc1⟩ := IH v (pullD c u v s) (by omega) Hp hpre
        obtain ⟨hts1, hci1⟩ := hq1 (by have := (T.C_win v hin.1).2; exact this)
        have htr : (dvisit c n v (pullD c u v s)).trig = s.trig := by
          rw [htr1 hin.1, pullD_trig]
        obtain ⟨hd, hL'⟩ := graph_after T u tg i s _ hL v hg hvc hgp H1 hts1 hci1 htr hp
        rw [hd]
        obtain ⟨i', h1, h2, h3⟩ := ih (i + 1) _ hL' (by omega)
        exact ⟨i', h1, h2, RC_trans (RC_trans (RC_of_eq (pullD_r c u v s)) hrc1) h3⟩
      · obtain ⟨hc, hL'⟩ := graph_skip T u tg i s hL hu v hg hin
        rw [dloopF_skip c _ u true k i s v hg' hc]
        exact ih (i + 1) s hL' (by omega)

/-- CS: under GI and the call precondition, a call satisfies the postcondition -/
theorem CS (hkey : ∀ s, KeyHyp T s → KeyOut T s (locateNext c s))
    (hbud : ∀ v, (T.kids v).length < c.bud ∧ (c.gsucc v).length < c.bud) :
    ∀ n u s, T.q u - T.p u < n → GI T s → CPre T u s → CPost T u s (dvisit c n u s) := by
  intro n
  induction n with
  | zero => intro u s h; omega
  | succ n ih =>
    intro u s hn H hpre
    show CPost T u s (dExit u (dloopF c (dvisit c n) u (dEnter c u s).1 c.bud 0 (dEnter c u s).2))
    obtain ⟨hci, hc1, hok, hfr⟩ := hpre
    rcases hfr with ⟨hp, hCfr⟩ | ⟨huP, hpu, hq, hdesc⟩
    · cases hC : inCW I u with
      | false =>
        rw [dEnter_freshP T s H u hC hp]
        show CPost T u s (dExit u (dloopF c (dvisit c n) u false c.bud 0 (stampIn u s)))
        have hL := tree_start_P T s H hok u hC hp hci hc1
        obtain ⟨i', hL', hend, hrc⟩ :=
          tree_loop T hkey n ih u hC (by omega) c.bud 0 _ hL (by have := (hbud u).1; omega)
        obtain ⟨H2, hok2, htr2, hr2, hq1, hq2⟩ := tree_exit T u hC i' _ hL' hend
        refine ⟨H2, hq1, hq2, fun h => by rw [hC] at h; exact absurd h (by simp), fun _ => hok2, ?_⟩
        exact RC_trans (RC_trans (RC_of_eq rfl) hrc) (RC_of_eq hr2)
      | true =>
        obtain ⟨hpar, hone, hbr, hpl⟩ := hCfr hC
        have hvc : u ∈ s.vc := (H.vc u).mpr ⟨hC, by omega⟩
        rw [dEnter_C c u s hvc]
        show CPost T u s (dExit u (dloopF c (dvisit c n) u true c.bud 0 (enterC c u s)))
        have hL := graph_start T s H u hC hp hci hpar hone hbr hpl
        obtain ⟨i', hL', hend, hrc⟩ :=
          graph_loop T n ih u hC (by omega) s.trig c.bud 0 _ hL (by have := (hbud u).2; omega)
        obtain ⟨H2, hts2, hci2, htr2, hr2⟩ := graph_exit T u s.trig i' _ hL' hC hend
        have hur := T.C_ne_root u hC
        have hcw := (T.C_win u hC).2
        refine ⟨H2, fun _ => ⟨hts2, hci2⟩, fun h => by omega, fun _ => by rw [htr2]; exact hL'.2.2.2.2.1,
          fun hn' => ?_, ?_⟩
        · have hpC : inCW I (T.par u) = true := by
            cases h : inCW I (T.par u) with
            | true => rfl
            | false => exact absurd ⟨hC, h⟩ hn'
          intro hb
          exact absurd hb (T.not_BB_kid (T.par u) u hpC (T.kid_par u hur) _ (by have := T.p_lt_q u; omega)
            (by omega))
        · exact RC_trans (RC_trans (RC_of_eq rfl) hrc) (RC_of_eq hr2)
    · rw [dEnter_res T s H u huP hpu]
      show CPost T u s (dExit u (dloopF c (dvisit c n) u false c.bud 0 { s with vis := u :: s.vis }))
      have hL := tree_start_resume T s H hok u huP hpu hq hci hc1 hdesc
      obtain ⟨i', hL', hend, hrc⟩ :=
        tree_loop T hkey n ih u huP (by omega) c.bud 0 _ hL (by have := (hbud u).1; omega)
      obtain ⟨H2, hok2, htr2, hr2, hq1, hq2⟩ := tree_exit T u huP i' _ hL' hend
      refine ⟨H2, hq1, hq2, fun h => by rw [huP] at h; exact absurd h (by simp), fun _ => hok2, ?_⟩
      exact RC_trans (RC_trans (RC_of_eq rfl) hrc) (RC_of_eq hr2)

end

end LNF.Reducible.DfsDel
