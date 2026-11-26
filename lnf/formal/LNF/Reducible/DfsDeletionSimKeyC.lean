module

public import LNF.Reducible.DfsDeletionSimKeyB
import LNF.Reducible.DfsDeletionMinEv
import LNF.Reducible.DfsDeletionMin

public section

/-! KEY Step 4: the selection (`DFS_DELETION_PROOF.md` 5.6). In KEY's context (`KCtx`: GI, nothing pending,
    between blocks, `π` the W-top with `lev π = ts`):
    * every candidate is `π` (class (a), `lev = ts`) or has an anchor event with `lev > ts`;
    * Fact N: a class (b)/(c) candidate has `g ≥ pre_W(t*)`, and `q* = par t*` has `N(q*) = pre_W(t*)`;
    * `lev` is injective on candidates (anchors are distinct `P`-events, ordered alike in `J` and `W`);
    * hence `minCand` returns `(lev q*, q*, pre t*, t*)`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- KEY's context -/
structure KCtx (T : Tgt c I) (s : DS W) (π : W) : Prop where
  H : GI T s
  vc : s.vc ≠ []
  ci : s.ci1 = none
  np : ∀ t, s.trig = some t → t ∉ s.vc
  bb : T.BB s.ts
  top : T.isTop s.ts π
  πP : inCW I π = false
  levπ : lev c s π = s.ts
  θ1 : I.a c.y ≤ levTgt c s
  θ2 : levTgt c s ≤ s.ts

/-- a candidate: a potential parent outside `vc` of some `vc` vertex -/
def IsCand (c : Cfg W) (s : DS W) (q : W) : Prop := ∃ z ∈ s.vc, q ∈ c.root :: c.gpred z ∧ q ∉ s.vc

namespace Tgt
variable (T : Tgt c I)

theorem timeOf_inj (e1 e2 : W × Bool) (h : timeOf T.p T.q e1 = timeOf T.p T.q e2) : e1 = e2 := by
  obtain ⟨v1, b1⟩ := e1
  obtain ⟨v2, b2⟩ := e2
  cases b1 <;> cases b2 <;> simp [timeOf] at h
  · rw [T.p_inj _ _ h]
  · exact absurd h (T.p_ne_q v1 v2)
  · exact absurd h.symm (T.p_ne_q v2 v1)
  · rw [T.q_inj _ _ h]

/-- an old time of a `P`-event is at least its W time -/
theorem timeOf_le (e : W × Bool) (h : inCW I e.1 = false) : timeOf T.p T.q e ≤ timeOf I.a I.b e := by
  obtain ⟨v, b⟩ := e
  cases b <;> simp [timeOf]
  · exact T.p_le_a v h
  · exact T.q_le_b v h

/-- distinct `P`-events have distinct old times, ordered as in `W` -/
theorem order_iff (e1 e2 : W × Bool) (h1 : inCW I e1.1 = false) (h2 : inCW I e2.1 = false) :
    timeOf I.a I.b e1 < timeOf I.a I.b e2 → timeOf T.p T.q e1 < timeOf T.p T.q e2 := by
  intro h
  rcases Nat.lt_trichotomy (timeOf T.p T.q e1) (timeOf T.p T.q e2) with h' | h' | h'
  · exact h'
  · rw [T.timeOf_inj e1 e2 h'] at h; exact absurd h (Nat.lt_irrefl _)
  · have := T.order e2 e1 h2 h1 h'; omega

end Tgt

section
variable (T : Tgt c I)

/-- Step 2: a candidate is `π`, or of class (b)/(c) with an anchor -/
theorem cand_class (s : DS W) (π : W) (K : KCtx T s π) (q : W) (hq : IsCand c s q) :
    inCW I q = false ∧ s.ts < T.e q ∧
    ((T.g q ≤ s.ts ∧ q = π) ∨
     (s.ts < T.g q ∧ ∃ e : W × Bool, inCW I e.1 = false ∧ timeOf T.p T.q e + 1 = T.g q ∧
        lev c s q = timeOf I.a I.b e + 1 ∧ (e.2 = true → e.1 ∈ T.kids q) ∧ (e.2 = false → e.1 = q))) := by
  obtain ⟨z, hz, hqz, hqv⟩ := hq
  have hP := cand_P T s K.H K.bb z hz q hqz hqv
  have he := cand_e T s K.H K.bb z hz q hqz hqv
  refine ⟨hP, he, ?_⟩
  by_cases hg : T.g q ≤ s.ts
  · left
    exact ⟨hg, T.top_unique s.ts q π (T.top_of_group q hP s.ts K.bb hg he) K.top⟩
  · right
    exact ⟨by omega, anchor_bc T s K.H K.np K.θ1 K.θ2 q hP (by omega) he⟩

/-- `lev ≥ ts` on candidates, with equality only at `π` -/
theorem cand_lev (s : DS W) (π : W) (K : KCtx T s π) (q : W) (hq : IsCand c s q) :
    s.ts ≤ lev c s q ∧ (lev c s q = s.ts → q = π) := by
  obtain ⟨_, _, h⟩ := cand_class T s π K q hq
  rcases h with ⟨_, e⟩ | ⟨hg, e, heP, hW, hJ, _, _⟩
  · subst e; rw [K.levπ]; exact ⟨Nat.le_refl _, fun _ => rfl⟩
  · have := T.timeOf_le e heP
    exact ⟨by omega, fun h => by omega⟩

/-- Fact N for class (b)/(c): the group point is not before W's next block root -/
theorem factN (s : DS W) (π : W) (K : KCtx T s π) (tstar : W) (_htv : tstar ∈ s.vc)
    (hmin : ∀ z ∈ s.vc, T.p tstar ≤ T.p z) (q : W) (hq : IsCand c s q) (hg : s.ts < T.g q) :
    T.p tstar ≤ T.g q := by
  obtain ⟨z, hz, hqz, hqv⟩ := hq
  have hP := cand_P T s K.H K.bb z hz q hqz hqv
  by_cases h : T.p tstar ≤ T.g q
  · exact h
  · exfalso
    have hzp := hmin z hz
    obtain ⟨t, htK, htC, htp⟩ := T.grp_first q hP ⟨z, cand_grp T s K.H z hz q hqz, by omega⟩
    have := hmin t ((K.H.vc t).mpr ⟨htC, by omega⟩)
    omega

/-- `lev` separates candidates -/
theorem lev_inj (s : DS W) (π : W) (K : KCtx T s π) (q1 q2 : W) (h1 : IsCand c s q1) (h2 : IsCand c s q2)
    (h : lev c s q1 = lev c s q2) : q1 = q2 := by
  obtain ⟨_, _, c1⟩ := cand_class T s π K q1 h1
  obtain ⟨_, _, c2⟩ := cand_class T s π K q2 h2
  rcases c1 with ⟨_, e1⟩ | ⟨g1, a1, a1P, a1W, a1J, a1t, a1f⟩
  · rcases c2 with ⟨_, e2⟩ | ⟨g2, a2, a2P, a2W, a2J, _, _⟩
    · rw [e1, e2]
    · have := T.timeOf_le a2 a2P
      subst e1; rw [K.levπ] at h; omega
  · rcases c2 with ⟨_, e2⟩ | ⟨g2, a2, a2P, a2W, a2J, a2t, a2f⟩
    · have := T.timeOf_le a1 a1P
      subst e2; rw [K.levπ] at h; omega
    · have hJ : timeOf I.a I.b a1 = timeOf I.a I.b a2 := by omega
      have hW : timeOf T.p T.q a1 = timeOf T.p T.q a2 := by
        rcases Nat.lt_trichotomy (timeOf T.p T.q a1) (timeOf T.p T.q a2) with h' | h' | h'
        · have := T.order a1 a2 a1P a2P h'; omega
        · exact h'
        · have := T.order a2 a1 a2P a1P h'; omega
      have ea := T.timeOf_inj a1 a2 hW
      obtain ⟨v, b⟩ := a1
      cases b with
      | true =>
        have k1 := a1t rfl
        have k2 := a2t (by rw [← ea])
        rw [← ea] at k2
        rw [← T.par_of_kid q1 v k1, ← T.par_of_kid q2 v k2]
      | false =>
        have k1 := a1f rfl
        have k2 := a2f (by rw [← ea])
        rw [← ea] at k2
        simp only at k1 k2
        rw [← k1, ← k2]

/-- the selection: `minCand` returns W's next block root `t*` under `q* = par t*` -/
theorem key_select (s : DS W) (π : W) (K : KCtx T s π) :
    ∃ tstar, tstar ∈ s.vc ∧ (∀ z ∈ s.vc, T.p tstar ≤ T.p z) ∧ inCW I (T.par tstar) = false ∧
      minCand c (cand c s) = some (lev c s (T.par tstar), T.par tstar, s.pre tstar, tstar) ∧
      ((T.g (T.par tstar) ≤ s.ts ∧ T.par tstar = π ∧ T.p tstar = s.ts) ∨
       (s.ts < T.g (T.par tstar) ∧ T.g (T.par tstar) = T.p tstar)) := by
  obtain ⟨ts', hts'v, hmin⟩ := exists_min T.p s.vc K.vc
  have htC := ((K.H.vc ts').mp hts'v).1
  have hge := ((K.H.vc ts').mp hts'v).2
  have hr := T.C_ne_root ts' htC
  have hk := T.kid_par ts' hr
  -- `q* = par t*` is a `P`-vertex: a `C`-parent would be open now
  have hqP : inCW I (T.par ts') = false := by
    cases hC : inCW I (T.par ts') with
    | false => rfl
    | true =>
      exfalso
      have hin := T.kid_in _ _ hk
      by_cases h : s.ts ≤ T.p (T.par ts')
      · have := hmin _ ((K.H.vc _).mpr ⟨hC, h⟩); omega
      · exact K.bb _ hC ⟨by omega, by have := T.p_lt_q ts'; omega⟩
  have hgrp := (T.grp_least _ ts' hqP hk htC).1
  have hqpre : T.par ts' ∈ c.root :: c.gpred ts' := by
    unfold grpOf at hgrp
    have := (List.mem_filter.mp hgrp).2
    simp only [decide_eq_true_eq] at this
    rcases this with e | e
    · rw [e]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ ((T.gsym _ _).mpr e)
  have hqv : T.par ts' ∉ s.vc := fun m => by rw [((K.H.vc _).mp m).1] at hqP; exact absurd hqP (by simp)
  have hqC : IsCand c s (T.par ts') := ⟨ts', hts'v, hqpre, hqv⟩
  -- N(q*) = pre_W(t*)
  have hrr := T.root_rng _ ts' hqP hk htC
  have := T.p_lt_q ts'
  have hNq : (T.g (T.par ts') ≤ s.ts ∧ T.par ts' = π ∧ T.p ts' = s.ts) ∨
      (s.ts < T.g (T.par ts') ∧ T.g (T.par ts') = T.p ts') := by
    by_cases hg : T.g (T.par ts') ≤ s.ts
    · left
      have he : s.ts < T.e (T.par ts') := by omega
      have htop := T.top_of_group _ hqP s.ts K.bb hg he
      obtain ⟨w, _, hwC, hwp⟩ := T.entry_at_top _ hqP s.ts htop hg he
      have := hmin w ((K.H.vc w).mpr ⟨hwC, by omega⟩)
      exact ⟨hg, T.top_unique _ _ _ htop K.top, by omega⟩
    · right
      have := factN T s π K ts' hts'v hmin _ hqC (by omega)
      exact ⟨by omega, by omega⟩
  -- the candidate list is not empty
  have hpot : ∃ e, potPar c s ts' = some e := by
    apply minPair_some
    intro e
    have : (lev c s (T.par ts'), T.par ts') ∈
        ((c.root :: c.gpred ts').filter (fun p => decide (p ∉ s.vc))).map (fun p => (lev c s p, p)) :=
      List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hqpre, by simpa using hqv⟩, rfl⟩
    rw [e] at this; exact absurd this (by simp)
  obtain ⟨e0, he0⟩ := hpot
  have hcand0 : (e0.1, e0.2, s.pre ts', ts') ∈ cand c s :=
    List.mem_filterMap.mpr ⟨ts', hts'v, by rw [he0]; rfl⟩
  have hne : cand c s ≠ [] := fun e => by rw [e] at hcand0; exact absurd hcand0 (by simp)
  obtain ⟨m, hm⟩ : ∃ m, minCand c (cand c s) = some m := by
    cases h : cand c s with
    | nil => exact absurd h hne
    | cons a l => exact ⟨_, rfl⟩
  obtain ⟨ev, p, k, t⟩ := m
  obtain ⟨htv, hpt, hpv, hev, hk'⟩ := minCand_parent c s ev p k t hm
  have hpC : IsCand c s p := ⟨t, htv, hpt, hpv⟩
  have hevle := locateNext_ev_le c T.lab_inj s _ hm ts' (T.par ts') hts'v hqpre hqv
  simp only at hevle
  -- `p = q*`
  have hpq : p = T.par ts' := by
    rcases hNq with ⟨_, hqπ, _⟩ | ⟨hg, hgp⟩
    · have := cand_lev T s π K (T.par ts') hqC
      rw [hqπ] at this
      have hp := cand_lev T s π K p hpC
      rw [hqπ]
      exact hp.2 (by rw [← hev]; have := this.2; rw [hqπ] at hevle; rw [K.levπ] at hevle; omega)
    · obtain ⟨_, _, cp⟩ := cand_class T s π K p hpC
      obtain ⟨_, _, cq⟩ := cand_class T s π K _ hqC
      rcases cq with ⟨hgq, _⟩ | ⟨_, aq, aqP, aqW, aqJ, _, _⟩
      · omega
      rcases cp with ⟨hgp', hpπ⟩ | ⟨hgp', ap, apP, apW, apJ, _, _⟩
      · exfalso
        subst hpπ
        obtain ⟨w, _, hwC, hwp⟩ := T.entry_at_top p K.πP s.ts K.top hgp'
          (cand_e T s K.H K.bb t htv p hpt hpv)
        have := hmin w ((K.H.vc w).mpr ⟨hwC, by omega⟩)
        omega
      · by_cases e : p = T.par ts'
        · exact e
        · exfalso
          have hJ : timeOf I.a I.b ap ≤ timeOf I.a I.b aq := by omega
          have hJ' : timeOf I.a I.b ap < timeOf I.a I.b aq := by
            rcases Nat.lt_or_eq_of_le hJ with h | h
            · exact h
            · exact absurd (lev_inj T s π K p _ hpC hqC (by omega)) e
          have hW := T.order_iff ap aq apP aqP hJ'
          have := factN T s π K ts' hts'v hmin p hpC hgp'
          omega
  subst hpq
  -- `t = t*`
  have hev' : ev = lev c s (T.par ts') := hev
  have ht : t = ts' := by
    have hlist := minPair_min c _ e0 he0
    have hmem := (List.mem_map.mp hlist.1)
    obtain ⟨p', hp'1, hp'2⟩ := hmem
    obtain ⟨hp'm, hp'v⟩ := List.mem_filter.mp hp'1
    have hp'C : IsCand c s p' := ⟨ts', hts'v, hp'm, by simpa using hp'v⟩
    have hk1 := hlist.2 (lev c s (T.par ts'), T.par ts')
      (List.mem_map.mpr ⟨_, List.mem_filter.mpr ⟨hqpre, by simpa using hqv⟩, rfl⟩)
    have hle1 := keyLt_false_le c _ _ hk1
    have hmn := (minCand_min c T.lab_inj _ _ hm).2 _ hcand0
    have hle2 := candLt_false_le c _ _ hmn
    simp only at hle1 hle2
    rw [← hp'2] at hle1 hle2
    simp only at hle1 hle2
    have hlev : lev c s p' = lev c s (T.par ts') := by omega
    have hp'q := lev_inj T s π K p' _ hp'C hqC hlev
    have he0' : e0 = (lev c s (T.par ts'), T.par ts') := by rw [← hp'2, hp'q]
    rw [he0'] at hmn
    unfold candLt at hmn
    simp only [decide_eq_false_iff_not, not_or, not_and] at hmn
    have hpre : ¬ s.pre ts' < k := ((hmn.2 (by rw [hev'])).2 trivial).1
    rw [hk'] at hpre
    have htge := ((K.H.vc t).mp htv).2
    rw [K.H.pre ts', ite_eq_right (by omega), K.H.pre t, ite_eq_right (by omega)] at hpre
    have hgl := (T.grp_least _ ts' hqP hk htC).2 t (cand_grp T s K.H t htv _ hpt) (hmin t htv)
    exact T.wh.old.ainj _ _ (by omega)
  subst ht
  refine ⟨t, htv, hmin, hqP, ?_, hNq⟩
  rw [hm, hev', hk']

end

end LNF.Reducible.DfsDel
