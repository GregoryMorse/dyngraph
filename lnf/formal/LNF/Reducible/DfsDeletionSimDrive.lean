module

public import LNF.Reducible.DfsDeletionSimKeyF
import LNF.Reducible.DfsDeletionInit

public section

/-! Start, passes and the driver (`DFS_DELETION_PROOF.md` 5.1, 5.9, Section 6): `delInit`'s set-up state
    satisfies GI at `c0`, KEY's initial case hangs the first block root, each pass `visit(r)` meets
    CS(resume) and either finishes (`vc = {}`, `ci1 = c1`) or restores the driver invariant with a
    strictly higher root, and the final GI state is `J_W`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- the old state is the walk's input `J` -/
structure OldS (I : WIn W) (s : DS W) : Prop where
  tr : s.tr = I.T0
  pre : ∀ v, s.pre v = I.a v
  post : ∀ v, s.post v = I.b v
  revA : ∀ v, s.rev (I.a v) = v
  revB : ∀ v, s.rev (I.b v) = v

variable (c) in
/-- `delInit`'s set-up state before the first `locateNext` -/
@[expose] def initS (s : DS W) : DS W :=
  { s with tr := removeEdge c s.tr c.x c.y, vc := subTree c (removeEdge c s.tr c.x c.y) c.y, vis := [],
           ci0 := s.pre c.y, ci1 := none, ts := s.pre c.y, trig := none, r := none, done := [], lg := [] }

theorem delInit_eq (s : DS W) (h : s.tr.pred c.y = some c.x) :
    delInit c s = some (locateNext c (initS c s)) := by
  unfold delInit initS
  rw [ite_eq_left h]

theorem erase_eq_filter_ne (a : W) : ∀ l : List W, l.Nodup → l.erase a = l.filter (fun k => decide (k ≠ a)) := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons b l ih =>
    intro h
    obtain ⟨hb, hl⟩ := List.nodup_cons.mp h
    by_cases e : b = a
    · subst e
      have h1 : (b :: l).erase b = l := List.erase_cons_head b l
      have h2 : (b :: l).filter (fun k => decide (k ≠ b)) = l.filter (fun k => decide (k ≠ b)) := by
        simp
      rw [h1, h2]
      exact (List.filter_eq_self.mpr (fun k hk => by
        have : k ≠ b := fun e' => hb (e' ▸ hk)
        simpa using this)).symm
    · have h1 : (b :: l).erase a = b :: l.erase a := by simp [e]
      have h2 : (b :: l).filter (fun k => decide (k ≠ a)) = b :: l.filter (fun k => decide (k ≠ a)) := by
        simp [e]
      rw [h1, h2, ih hl]

/-- the measure of the passes: the pass root strictly climbs -/
def DInv (T : Tgt c I) (s : DS W) : Prop :=
  GI T s ∧ s.ci1 = none ∧ (∃ t, s.trig = some t ∧ t ∈ s.vc) ∧ (∃ R, s.r = some R) ∧
    ∀ w, T.act s.ts w → T.p w < I.a c.y

/-- the end of the run -/
@[expose] def DFin (T : Tgt c I) (s : DS W) : Prop :=
  GI T s ∧ s.vc = [] ∧ s.ts = T.c1 + 1 ∧ s.ci1 = some T.c1

section
variable (T : Tgt c I)

include T in
theorem subTree_init (s : DS W) (O : OldS I s) (w : W) :
    w ∈ subTree c (removeEdge c s.tr c.x c.y) c.y ↔ inCW I w = true := by
  rw [O.tr]
  have Od := T.wh.old
  have hmem : c.y ∈ kidsOf c I.T0 c.x := Od.attached c.y c.x T.xy
  have hy := T.wh.y_root
  have hb : sz I.a I.b c.y ≤ c.wbud := by
    have h1 := T.wbud_ok
    have h2 := Od.rootAll c.y
    unfold sz at h1 ⊢
    omega
  have hxy : ¬ Desc I.a I.b c.y c.x := by
    have := Od.kidIn c.x c.y hmem
    intro hd; have := hd.1; omega
  have hag : ∀ v, v ≠ c.x → (removeEdge c I.T0 c.x c.y).succ v = I.T0.succ v := by
    intro v hv
    unfold removeEdge upd
    by_cases hr : c.x = c.root
    · simp [hr]
    · simp [hr, hv]
  have hsame : subTree c (removeEdge c I.T0 c.x c.y) c.y = subTree c I.T0 c.y := by
    unfold subTree
    exact subT_agree c I.T0 _ I.a I.b Od c.y c.x hag hxy (fun _ _ => trivial) c.wbud [c.y] []
      (fun z hz => by
        have : z = c.y := List.mem_singleton.mp hz
        subst this
        exact ⟨⟨Nat.le_refl _, Nat.le_refl _⟩, hy⟩)
  rw [hsame, subTree_iff c I.T0 I.a I.b Od c.y hy hb w]
  exact (inCW_iff c I T.wh w).symm

/-- 5.1: GI holds after the detach, at `ts = c0`, with nothing pending -/
theorem GI_init (s : DS W) (O : OldS I s) : GI T (initS c s) := by
  have Od := T.wh.old
  have hmem : c.y ∈ kidsOf c I.T0 c.x := Od.attached c.y c.x T.xy
  have hay := O.pre c.y
  have hCy := (T.C_win c.y T.y_C).1
  have hc1 := C_le_c1 T c.y T.y_C
  have hCa : ∀ z, inCW I z = true → I.a c.y ≤ T.p z := fun z hz => (T.C_win z hz).1
  have hdesc : ∀ z w, inCW I z = true → w ∈ kidsOf c I.T0 z → inCW I w = true := by
    intro z w hz hw
    have hd := (inCW_iff c I T.wh z).mp hz
    have hk := Od.kidIn z w hw
    have h1 := hd.1
    have h2 := hd.2
    exact (inCW_iff c I T.wh w).mpr ⟨by omega, by omega⟩
  exact {
    pre := by
      intro v
      show s.pre v = if T.p v < s.pre c.y then T.p v else I.a v
      rw [hay, O.pre v]
      by_cases h : T.p v < I.a c.y
      · rw [ite_eq_left h]; exact (T.p_early v h).symm
      · rw [ite_eq_right h]
    post := by
      intro v
      show s.post v = if T.q v < s.pre c.y then T.q v else I.b v
      rw [hay, O.post v]
      by_cases h : T.q v < I.a c.y
      · rw [ite_eq_left h]; exact (T.q_early v h).symm
      · rw [ite_eq_right h]
    revP := by
      intro v h
      change T.p v < s.pre c.y at h
      rw [hay] at h
      show s.rev (T.p v) = v
      rw [T.p_early v h]; exact O.revA v
    revQ := by
      intro v h
      change T.q v < s.pre c.y at h
      rw [hay] at h
      show s.rev (T.q v) = v
      rw [T.q_early v h]; exact O.revB v
    revA := fun v _ => O.revA v
    revB := fun v _ => O.revB v
    vc := by
      intro z
      show z ∈ subTree c (removeEdge c s.tr c.x c.y) c.y ↔ inCW I z = true ∧ s.pre c.y ≤ T.p z
      rw [subTree_init T s O z, hay]
      exact ⟨fun h => ⟨h, hCa z h⟩, fun h => h.1⟩
    visC := by
      intro z hz
      show z ∈ ([] : List W) ↔ T.p z < s.pre c.y
      have := hCa z hz
      exact ⟨fun h => by simp at h, fun h => by omega⟩
    ppar := by
      intro v hv
      show (removeEdge c s.tr c.x c.y).pred v = I.T0.pred v
      have hvy : v ≠ c.y := fun e => by rw [e, T.y_C] at hv; cases hv
      rw [pred_removeEdge, O.tr, ite_eq_right (fun h => hvy h.2)]
    predC := by
      intro v z h hz
      by_cases e : v = c.y
      · rw [e]; exact T.y_C
      · change (removeEdge c s.tr c.x c.y).pred v = some z at h
        rw [pred_removeEdge, O.tr, ite_eq_right (fun h' => e h'.2)] at h
        exact hdesc z v hz (Od.attached v z h)
    plist := by
      intro x hx
      show kidsOf c (removeEdge c s.tr c.x c.y) x = (T.kids x).filter (plFilt T (initS c s))
      have hf : (T.kids x).filter (plFilt T (initS c s)) = (T.kids x).filter (fun v => !inCW I v) := by
        refine List.filter_congr (fun w _ => ?_)
        show (!inCW I w || decide (T.p w < s.pre c.y) ||
          (decide ((none : Option W) = some w) && decide (w ∈ subTree c (removeEdge c s.tr c.x c.y) c.y))) =
          !inCW I w
        rw [hay]
        cases hC : inCW I w
        · simp
        · have := hCa w hC
          have hd : decide (T.p w < I.a c.y) = false := by simp; omega
          simp [hd]
      rw [hf, T.kids_P x hx, kidsOf_removeEdge, O.tr]
      by_cases e : x = c.x
      · rw [ite_eq_left e, e]; exact erase_eq_filter_ne c.y _ (Od.twf.nodup c.x)
      · rw [ite_eq_right e]
        symm
        apply List.filter_eq_self.mpr
        intro k hk
        have : k ≠ c.y := fun e' => e (Od.twf.disj x c.x c.y (e' ▸ hk) hmem)
        simpa using this
    cpar := by
      intro z hz hp
      change T.p z < s.pre c.y at hp
      have := hCa z hz
      exfalso; omega
    clist := by
      intro z hz hp
      change T.p z < s.pre c.y at hp
      have := hCa z hz
      exfalso; omega
    cstale := by
      intro z hz w hw _
      change w ∈ kidsOf c (removeEdge c s.tr c.x c.y) z at hw
      have hzx : z ≠ c.x := fun e => by rw [e, T.x_P] at hz; cases hz
      rw [kidsOf_removeEdge, O.tr, ite_eq_right hzx] at hw
      exact hdesc z w hz hw
    inv := ⟨by
        show TWF c (removeEdge c s.tr c.x c.y)
        rw [O.tr]; exact removeEdge_wf c I.T0 Od.twf c.x c.y hmem,
      fun m => by
        have := (subTree_init T s O c.root).mp m
        rw [T.root_P] at this; cases this⟩
    ts0 := by show I.a c.y ≤ s.pre c.y; omega
    tsle := by show s.pre c.y ≤ T.c1 + 1; omega
    ci0a := by show I.a c.y ≤ s.pre c.y; omega
    ci0b := Nat.le_refl _
    ci0c := fun v h => h
    ci1 := Or.inl rfl
    ci1a := fun _ => rfl
    ci1b := fun h => by simp [initS] at h
    trig := fun t h => by simp [initS] at h
    trigMin := fun t h => by simp [initS] at h
    trigLast := fun t h => by simp [initS] at h
    pendPred := fun t h => by simp [initS] at h
    pr := fun r h => by simp [initS] at h }

/-- the first `locateNext` (KEY's initial case) establishes the driver invariant -/
theorem start_drive (hkey : ∀ s, KeyHyp T s → KeyOut T s (locateNext c s)) (s : DS W) (O : OldS I s) :
    DInv T (locateNext c (initS c s)) := by
  have G := GI_init T s O
  have hts : (initS c s).ts = I.a c.y := O.pre c.y
  have hy : c.y ∈ (initS c s).vc := (G.vc c.y).mpr ⟨T.y_C, by rw [hts]; exact (T.C_win c.y T.y_C).1⟩
  obtain ⟨G2, hp, hts2, hci, _, hR, _⟩ :=
    hkey _ ⟨G, List.ne_nil_of_mem hy, rfl, fun t h => by simp [initS] at h, Or.inl ⟨rfl, hts⟩⟩
  refine ⟨G2, hci, hp, hR, fun w hw => ?_⟩
  have := hw.1
  rw [hts2, hts] at this
  exact this

/-- an old ancestor of a `P`-vertex is a W-ancestor (the `P`-parents are kept) -/
theorem anc_W (R : W) :
    ∀ n q, I.a q - I.a R < n → inCW I q = false → ancJ I R q → T.p R ≤ T.p q ∧ T.q q ≤ T.q R := by
  have Od := T.wh.old
  intro n
  induction n with
  | zero => intro q h; omega
  | succ n ih =>
    intro q hn hq ⟨h1, h2⟩
    by_cases e : q = R
    · rw [e]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    have hqr : q ≠ c.root := by
      intro e'
      rw [e'] at h1
      have := (Od.rootAll R).1
      exact e (e'.trans (Od.ainj _ _ (by omega)))
    have hp := T.par_P q hq hqr
    have hin := Od.inner q (T.par q) R hp (fun e' => e e'.symm) h1 h2
    have hk := Od.kidIn (T.par q) q (Od.attached q (T.par q) hp)
    have hpP : inCW I (T.par q) = false := by
      cases hC : inCW I (T.par q) with
      | false => rfl
      | true =>
        have := T.kid_in _ _ (T.kid_par q hqr)
        have := T.C_sub (T.par q) q hC (by omega) (by omega)
        rw [hq] at this; cases this
    have := ih (T.par q) (by omega) hpP hin
    have := T.kid_in _ _ (T.kid_par q hqr)
    omega

/-- 5.9: a pass `visit(r)` either finishes the run or restores the driver invariant with a strictly
    higher root -/
theorem pass (hkey : ∀ s, KeyHyp T s → KeyOut T s (locateNext c s))
    (hbud : ∀ v, (T.kids v).length < c.bud ∧ (c.gsucc v).length < c.bud) (N : Nat)
    (hN : ∀ v, T.q v - T.p v < N) (s : DS W) (hd : DInv T s) (R : W) (hR : s.r = some R) :
    DFin T (dvisit c N R s) ∨
      (DInv T (dvisit c N R s) ∧ ∃ R', (dvisit c N R s).r = some R' ∧ I.a R' < I.a R) := by
  obtain ⟨H, hci, ⟨t, ht, htv⟩, _, hearly⟩ := hd
  obtain ⟨hRP, hRa, hRb, hRt⟩ := H.pr R hR
  have htC := ((H.vc t).mp htv).1
  have hge := ((H.vc t).mp htv).2
  have hqP := (H.trig t ht).2
  have hpR := T.early_p R hRa
  have hRW := anc_W T R (I.a (T.par t) - I.a R + 1) (T.par t) (by omega) hqP (hRt t ht htv)
  have hk := T.kid_in _ _ (T.kid_par t (T.C_ne_root t htC))
  have hc1t := C_le_c1 T t htC
  have := T.p_lt_q t
  have hpre : CPre T R s := ⟨hci, by omega, fun _ _ => ⟨t, ht, htv⟩,
    Or.inr ⟨hRP, by omega, by omega, fun w _ _ hw => hearly w hw⟩⟩
  obtain ⟨G', hlo, hhi, _, hok, hrc⟩ := CS T hkey hbud N R s (hN R) H hpre
  by_cases hc : T.c1 < T.q R
  · left
    obtain ⟨hts', hci'⟩ := hhi hc
    refine ⟨G', ?_, hts', hci'⟩
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro z hz
    obtain ⟨hzC, hzp⟩ := (G'.vc z).mp hz
    have := C_le_c1 T z hzC
    omega
  · right
    obtain ⟨hts', hci'⟩ := hlo (by omega)
    -- no `C`-vertex is open right after `R` exits
    have hbb : T.BB (dvisit c N R s).ts := by
      intro z hz ⟨a1, a2⟩
      rw [hts'] at a1 a2
      have hzR : z ≠ R := fun e => by rw [e, hRP] at hz; cases hz
      have := T.p_ne_q z R
      have := T.q_inj z R
      have := T.p_lt_q z
      rcases T.lam z R with h | h | h | h
      · have := T.C_sub z R hz h.1 h.2; rw [hRP] at this; cases this
      · have : T.q z ≠ T.q R := fun e => hzR (T.q_inj _ _ e)
        omega
      · omega
      · omega
    have hne : (dvisit c N R s).vc ≠ [] := by
      obtain ⟨z, hzC, hzq⟩ := T.c1_att
      have hzR : z ≠ R := fun e => by rw [e, hRP] at hzC; cases hzC
      have : T.p z ≠ T.q R := T.p_ne_q z R
      have : T.q z ≠ T.q R := fun e => hzR (T.q_inj _ _ e)
      have hzv : z ∈ (dvisit c N R s).vc := by
        refine (G'.vc z).mpr ⟨hzC, ?_⟩
        rw [hts']
        by_cases h : T.q R + 1 ≤ T.p z
        · exact h
        · exact absurd ⟨by rw [hts']; omega, by rw [hts']; omega⟩ (hbb z hzC)
      exact List.ne_nil_of_mem hzv
    obtain ⟨t', ht', htv'⟩ := hok (fun ⟨h, _⟩ => by rw [hRP] at h; cases h) hbb hne
    obtain ⟨R', hR', hanc⟩ := hrc R hR
    refine ⟨⟨G', hci', ⟨t', ht', htv'⟩, ⟨R', hR'⟩, fun w ⟨a1, a2⟩ => ?_⟩, R', hR', ?_⟩
    · rw [hts'] at a1 a2
      have hwR : w ≠ R := fun e => by rw [e] at a2; omega
      have := T.p_ne_q w R
      rcases T.lam w R with h | h | h | h
      · have : T.p w ≠ T.p R := fun e => hwR (T.p_inj _ _ e)
        omega
      · omega
      · have := T.p_lt_q R; omega
      · omega
    · -- the new root is a proper old ancestor of `R`
      obtain ⟨h1, h2⟩ := hanc
      have hne' : R' ≠ R := by
        intro e
        obtain ⟨hR'P, _, _, hR't⟩ := G'.pr R' hR'
        have htC' := ((G'.vc t').mp htv').1
        have hge' := ((G'.vc t').mp htv').2
        rw [hts'] at hge'
        rw [e] at hR't
        have := anc_W T R (I.a (T.par t') - I.a R + 1) (T.par t') (by omega) (G'.trig t' ht').2
          (hR't t' ht' htv')
        have := T.kid_in _ _ (T.kid_par t' (T.C_ne_root t' htC'))
        have := T.p_lt_q t'
        omega
      have : I.a R' ≠ I.a R := fun e => hne' (T.wh.old.ainj _ _ e)
      omega

/-- the passes: at most `a(y)` of them -/
theorem drive (hkey : ∀ s, KeyHyp T s → KeyOut T s (locateNext c s))
    (hbud : ∀ v, (T.kids v).length < c.bud ∧ (c.gsucc v).length < c.bud) (N : Nat)
    (hN : ∀ v, T.q v - T.p v < N) :
    ∀ K s, (DInv T s ∧ ∀ R, s.r = some R → I.a R < K) ∨ DFin T s → DFin T (delRun c N K s) := by
  intro K
  induction K with
  | zero =>
    intro s h
    rcases h with ⟨hd, hK⟩ | hf
    · obtain ⟨R, hR⟩ := hd.2.2.2.1
      exact absurd (hK R hR) (Nat.not_lt_zero _)
    · exact hf
  | succ K ih =>
    intro s h
    rcases h with ⟨hd, hK⟩ | hf
    · obtain ⟨t, _, htv⟩ := hd.2.2.1
      obtain ⟨R, hR⟩ := hd.2.2.2.1
      have hne : s.vc ≠ [] := List.ne_nil_of_mem htv
      have hg : s.r.getD c.root = R := by rw [hR]; rfl
      show DFin T (if s.vc = [] then s else delRun c N K (dvisit c N (s.r.getD c.root) s))
      rw [ite_eq_right hne, hg]
      apply ih
      rcases pass T hkey hbud N hN s hd R hR with hf | ⟨hd', R', hR', hlt⟩
      · exact Or.inr hf
      · refine Or.inl ⟨hd', fun R2 h2 => ?_⟩
        rw [hR'] at h2
        have := hK R hR
        rw [← Option.some.inj h2]; omega
    · show DFin T (if s.vc = [] then s else delRun c N K (dvisit c N (s.r.getD c.root) s))
      rw [ite_eq_left hf.2.1]; exact hf

/-- Section 6: the final GI state is `J_W` -/
theorem fin_JW (S : DS W) (hf : DFin T S) :
    (∀ v, S.pre v = T.p v) ∧ (∀ v, S.post v = T.q v) ∧ (∀ v, S.rev (T.p v) = v) ∧
      (∀ v, S.rev (T.q v) = v) ∧ (∀ v, v ≠ c.root → S.tr.pred v = some (T.par v)) ∧
      ∀ v, kidsOf c S.tr v = T.kids v := by
  obtain ⟨H, hvc, hts, _⟩ := hf
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v hv => ?_, fun v => ?_⟩
  · rw [H.pre v, hts]
    by_cases h : T.p v < T.c1 + 1
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (T.late_p v (by omega)).symm
  · rw [H.post v, hts]
    by_cases h : T.q v < T.c1 + 1
    · rw [ite_eq_left h]
    · rw [ite_eq_right h]; exact (T.late_q v (by omega)).symm
  · by_cases h : T.p v < T.c1 + 1
    · exact H.revP v (by rw [hts]; exact h)
    · have := T.late_p v (by omega)
      rw [this]; exact H.revA v (by rw [hts]; omega)
  · by_cases h : T.q v < T.c1 + 1
    · exact H.revQ v (by rw [hts]; exact h)
    · have := T.late_q v (by omega)
      rw [this]; exact H.revB v (by rw [hts]; omega)
  · cases hC : inCW I v with
    | false => rw [H.ppar v hC]; exact T.par_P v hC hv
    | true => exact H.cpar v hC (by rw [hts]; have := C_le_c1 T v hC; omega)
  · cases hC : inCW I v with
    | false =>
      rw [H.plist v hC]
      apply List.filter_eq_self.mpr
      intro w _
      unfold plFilt
      cases hw : inCW I w
      · simp
      · have := C_le_c1 T w hw
        have : T.p w < S.ts := by rw [hts]; omega
        simp [this]
    | true =>
      have hlt : T.p v < S.ts := by rw [hts]; have := C_le_c1 T v hC; omega
      have h1 : (kidsOf c S.tr v).filter (fun w => decide (T.p w < S.ts)) = kidsOf c S.tr v := by
        apply List.filter_eq_self.mpr
        intro w hw
        by_cases h : T.p w < S.ts
        · simp [h]
        · have := H.cstale v hC w hw (by omega)
          have := C_le_c1 T w this
          rw [hts] at h; omega
      have h2 : (T.kids v).filter (fun w => decide (T.p w < S.ts)) = T.kids v := by
        apply List.filter_eq_self.mpr
        intro w hw
        have hk := T.kid_in v w hw
        have := T.C_sub v w hC (by omega) (by omega)
        have := C_le_c1 T w this
        have : T.p w < S.ts := by rw [hts]; omega
        simp [this]
      rw [← h1, ← h2]
      exact H.clist v hC hlt

/-- Theorem 1 relative to the target: `delInit` succeeds and `delRun` ends in `J_W` -/
theorem thm1 (hbud : ∀ v, (T.kids v).length < c.bud ∧ (c.gsucc v).length < c.bud) (N K : Nat)
    (hN : ∀ v, T.q v - T.p v < N) (hK : I.a c.y ≤ K) (s : DS W) (O : OldS I s) :
    ∃ s1, delInit c s = some s1 ∧ DFin T (delRun c N K s1) := by
  have hx : s.tr.pred c.y = some c.x := by rw [O.tr]; exact T.xy
  refine ⟨_, delInit_eq s hx, drive T (KEY T) hbud N hN K _ (Or.inl ⟨start_drive T (KEY T) s O, ?_⟩)⟩
  intro R hR
  obtain ⟨_, h2, _⟩ := (start_drive T (KEY T) s O).1.pr R hR
  omega

end

end LNF.Reducible.DfsDel
