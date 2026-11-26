module

public import LNF.Reducible.DfsDeletionSimKeyE
import LNF.Reducible.DfsDeletionRoot

public section

/-! KEY Steps 6-7 (`DFS_DELETION_PROOF.md` 5.6): GI after `locateNext`, with the pass root of `lca`
    an old ancestor of `y` and of the new trigger's parent (the climb stops on the path or at the root:
    its old entry time strictly drops and `wbud` bounds the root's span), and the theorem KEY. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- a climb whose measure strictly drops ends on the path or at the root -/
theorem climb_stop (c : Cfg W) (T : TreeS W) (path : List W) (Q : W → Prop) (μ : W → Nat)
    (hQ : ∀ w, Q w → w ≠ c.root → ∃ p, T.pred w = some p ∧ Q p ∧ μ p < μ w) :
    ∀ (n : Nat) (w : W), Q w → μ w < n → climb c T path n w ∈ path ∨ climb c T path n w = c.root := by
  intro n
  induction n with
  | zero => intro w _ h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro w hw hμ
    unfold climb
    by_cases h : w ∈ path ∨ w = c.root
    · rw [ite_eq_left h]; exact h
    · rw [ite_eq_right h]
      obtain ⟨p, hp, hQp, hlt⟩ := hQ w hw (fun e => h (Or.inr e))
      rw [hp]
      exact ih p hQp (by omega)

omit [DecidableEq W] in
/-- a pred-closed property holds along an ancestor path -/
theorem pathUp_closed (T : TreeS W) (Q : W → Prop) (hQ : ∀ w, Q w → ∀ p, T.pred w = some p → Q p) :
    ∀ (n : Nat) (v : W), Q v → ∀ e ∈ pathUp T n v, Q e := by
  intro n
  induction n with
  | zero =>
    intro v hv e he
    rw [show pathUp T 0 v = [v] from rfl] at he
    rw [List.mem_singleton.mp he]; exact hv
  | succ n ih =>
    intro v hv e he
    unfold pathUp at he
    cases hp : T.pred v with
    | none =>
      rw [hp] at he
      simp only [List.mem_singleton] at he
      rw [he]; exact hv
    | some p =>
      rw [hp] at he
      simp only [List.mem_cons] at he
      rcases he with h | h
      · rw [h]; exact hv
      · exact ih p (hQ v hv p hp) e h

section
variable (T : Tgt c I)

include T in
/-- a tree that keeps the old parents of `P`-vertices climbs from `P` to `P`, strictly up in the old
    numbering -/
theorem up_old (T2 : TreeS W) (hpp : ∀ w, inCW I w = false → T2.pred w = I.T0.pred w) (w p : W)
    (hw : inCW I w = false) (hp : T2.pred w = some p) :
    inCW I p = false ∧ I.a p < I.a w ∧ I.b w < I.b p := by
  rw [hpp w hw] at hp
  have hk := T.wh.old.kidIn p w (T.wh.old.attached w p hp)
  refine ⟨?_, hk.1, hk.2⟩
  cases hC : inCW I p with
  | false => rfl
  | true =>
    have hd := (inCW_iff c I T.wh p).mp hC
    have h1 := hd.1
    have h2 := hd.2
    have : inCW I w = true := (inCW_iff c I T.wh w).mpr ⟨by omega, by omega⟩
    rw [hw] at this; cases this

include T in
/-- the root of `lca` from a strict old ancestor of `y`: again one, an old ancestor of the start, and
    an old ancestor of the target `q` -/
theorem lca_ok (T2 : TreeS W) (hpp : ∀ w, inCW I w = false → T2.pred w = I.T0.pred w) (q st : W)
    (hq : inCW I q = false) (hst : inCW I st = false ∧ I.a st < I.a c.y ∧ I.b c.y < I.b st) :
    inCW I (lca c T2 st q) = false ∧ I.a (lca c T2 st q) < I.a c.y ∧ I.b c.y < I.b (lca c T2 st q) ∧
      ancJ I (lca c T2 st q) st ∧ ancJ I (lca c T2 st q) q := by
  have h1 := lca_closed c T2 st q
    (fun w => inCW I w = false ∧ I.a w < I.a c.y ∧ I.b c.y < I.b w ∧ I.a w ≤ I.a st ∧ I.b st ≤ I.b w)
    (fun w hw p hp => by
      obtain ⟨hwP, h1, h2, h3, h4⟩ := hw
      obtain ⟨hpP, ha, hb⟩ := up_old T T2 hpp w p hwP hp
      exact ⟨hpP, by omega, by omega, by omega, by omega⟩)
    ⟨hst.1, hst.2.1, hst.2.2, Nat.le_refl _, Nat.le_refl _⟩
  obtain ⟨hrP, hra, hrb, hrs1, hrs2⟩ := h1
  refine ⟨hrP, hra, hrb, ⟨hrs1, hrs2⟩, ?_⟩
  have hstop := climb_stop c T2 (pathUp T2 c.wbud q) (fun w => inCW I w = false)
    (fun w => I.a w - I.a c.root)
    (fun w hw hne => by
      obtain ⟨p, hp⟩ := T.wh.old.twf.tot w hne
      have hp2 : T2.pred w = some p := (hpp w hw).trans hp
      obtain ⟨hpP, ha, _⟩ := up_old T T2 hpp w p hw hp2
      have := (T.wh.old.rootAll p).1
      exact ⟨p, hp2, hpP, by omega⟩)
    c.wbud st hst.1
    (by
      have := T.wbud_ok
      unfold sz at this
      have := T.wh.old.rootAll st
      have := T.wh.old.ab st
      omega)
  show ancJ I (climb c T2 (pathUp T2 c.wbud q) c.wbud st) q
  rcases hstop with hin | hroot
  · have := pathUp_closed T2 (fun w => inCW I w = false ∧ I.a w ≤ I.a q ∧ I.b q ≤ I.b w)
      (fun w hw p hp => by
        obtain ⟨hwP, h1, h2⟩ := hw
        obtain ⟨hpP, ha, hb⟩ := up_old T T2 hpp w p hwP hp
        exact ⟨hpP, by omega, by omega⟩)
      c.wbud q ⟨hq, Nat.le_refl _, Nat.le_refl _⟩ _ hin
    exact ⟨this.2.1, this.2.2⟩
  · rw [hroot]; exact T.wh.old.rootAll q

/-- where `lca` starts: `x`, or the previous pass root -/
theorem start_ok (s : DS W) (H : GI T s) :
    (inCW I (rStart c s) = false ∧ I.a (rStart c s) < I.a c.y ∧ I.b c.y < I.b (rStart c s)) ∧
      ∀ R, s.r = some R → rStart c s = R := by
  unfold rStart
  cases hsr : s.r with
  | none =>
    have hk := T.wh.old.kidIn c.x c.y (T.wh.old.attached c.y c.x T.xy)
    exact ⟨⟨T.x_P, hk.1, hk.2⟩, fun R h => by cases h⟩
  | some R0 =>
    obtain ⟨h1, h2, h3, _⟩ := H.pr R0 hsr
    exact ⟨⟨h1, h2, h3⟩, fun R h => Option.some.inj h⟩

/-- Step 6: GI after `locateNext`, and the pass root only climbs -/
theorem GI_ln (s : DS W) (π : W) (K : KCtx T s π)
    (hcase : (s.trig = none ∧ s.ts = I.a c.y ∧ π = c.x) ∨
      (∃ tp, s.trig = some tp ∧ s.ts = T.q tp + 1 ∧ π = T.par tp ∧ inCW I tp = true))
    (ts' : W) (htv : ts' ∈ s.vc) (hmin : ∀ z ∈ s.vc, T.p ts' ≤ T.p z) (hqP : inCW I (T.par ts') = false)
    (hm : minCand c (cand c s) = some (lev c s (T.par ts'), T.par ts', s.pre ts', ts'))
    (hcls : (T.g (T.par ts') ≤ s.ts ∧ T.par ts' = π ∧ T.p ts' = s.ts) ∨
       (s.ts < T.g (T.par ts') ∧ T.g (T.par ts') = T.p ts')) :
    GI T (lnState c s (lev c s (T.par ts')) (T.par ts') ts') ∧
      RC I s (lnState c s (lev c s (T.par ts')) (T.par ts') ts') := by
  have H := K.H
  have htC := ((H.vc ts').mp htv).1
  have hge := ((H.vc ts').mp htv).2
  have hnt : ∀ w, inCW I w = false → w ≠ ts' := fun w hw e => by rw [e, htC] at hw; cases hw
  have hpp : ∀ w, inCW I w = false →
      (lnTree c s (lev c s (T.par ts')) (T.par ts') ts').pred w = I.T0.pred w :=
    fun w hw => (pred_lnTree_other c s _ _ ts' w (hnt w hw)).trans (H.ppar w hw)
  obtain ⟨hst, hstR⟩ := start_ok T s H
  have hL := lca_ok T _ hpp (T.par ts') (rStart c s) hqP hst
  refine ⟨{
      pre := H.pre, post := H.post, revP := H.revP, revQ := H.revQ, revA := H.revA, revB := H.revB,
      vc := H.vc, visC := H.visC, ppar := hpp, predC := ?_, plist := ?_, cpar := ?_, clist := ?_,
      cstale := ?_, inv := ?_, ts0 := H.ts0, tsle := H.tsle, ci0a := H.ci0a, ci0b := H.ci0b,
      ci0c := H.ci0c, ci1 := H.ci1, ci1a := H.ci1a, ci1b := H.ci1b, trig := ?_, trigMin := ?_,
      trigLast := ?_, pendPred := ?_, pr := ?_
    }, ?_⟩
  · intro v z h hz
    by_cases e : v = ts'
    · rw [e]; exact htC
    · change (lnTree c s _ _ ts').pred v = some z at h
      rw [pred_lnTree_other c s _ _ ts' v e] at h
      exact H.predC v z h hz
  · intro x hx
    by_cases e : x = T.par ts'
    · rw [e]; exact plist_ln T s π K hcase ts' htv hqP hcls
    · show kidsOf c (lnTree c s _ _ ts') x = _
      have hnk : ts' ∉ T.kids x := fun m => e ((T.kids_iff _ _).mp m).2.symm
      rw [kidsOf_lnTree_other c s _ _ ts' x e,
        kidsOf_relocBase c s.tr ts' x (by rw [H.plist x hx]; exact fun m => hnk (List.mem_filter.mp m).1),
        H.plist x hx]
      exact List.filter_congr (fun w hw => by
        rw [plFilt_ln T s K.np _ _ ts' htv w]
        have : w ≠ ts' := fun e' => hnk (e' ▸ hw)
        simp [this])
  · intro z hz hp
    have : z ≠ ts' := fun e => by rw [e] at hp; change T.p ts' < s.ts at hp; omega
    exact (pred_lnTree_other c s _ _ ts' z this).trans (H.cpar z hz hp)
  · intro z hz hp
    have hzq : z ≠ T.par ts' := fun e => by rw [e, hqP] at hz; cases hz
    show (kidsOf c (lnTree c s _ _ ts') z).filter (fun w => decide (T.p w < s.ts)) = _
    rw [kidsOf_lnTree_other c s _ _ ts' z hzq,
      kidsOf_relocBase_filter c s.tr ts' z _ (by simp only [decide_eq_false_iff_not]; omega)]
    exact H.clist z hz hp
  · intro z hz w hw hle
    have hzq : z ≠ T.par ts' := fun e => by rw [e, hqP] at hz; cases hz
    change w ∈ kidsOf c (lnTree c s _ _ ts') z at hw
    rw [kidsOf_lnTree_other c s _ _ ts' z hzq] at hw
    exact H.cstale z hz w (kidsOf_relocBase_sub c s.tr ts' z w hw) hle
  · show TWF c (lnTree c s _ _ ts') ∧ c.root ∉ s.vc
    have := (locateNext_wf c s H.inv.1 H.inv.2).1
    rw [locateNext_lnState c s _ _ _ _ hm] at this
    exact ⟨this, H.inv.2⟩
  · intro t ht
    have e : ts' = t := Option.some.inj ht
    rw [← e]; exact ⟨htC, hqP⟩
  · intro t ht _ z hz
    have e : ts' = t := Option.some.inj ht
    rw [← e]; exact hmin z hz
  · intro t ht hn
    have e : ts' = t := Option.some.inj ht
    rw [← e] at hn; exact absurd htv hn
  · intro t ht _
    have e : ts' = t := Option.some.inj ht
    rw [← e]
    show (lnTree c s _ _ ts').pred ts' = some (T.par ts')
    rcases pred_lnTree_t c s (lev c s (T.par ts')) (T.par ts') ts' with h | ⟨hroot, h⟩
    · exact h
    · rw [h]
      obtain ⟨q0, hq0⟩ := H.inv.1.tot ts' (T.C_ne_root ts' htC)
      rw [pred_relocBase_t c s.tr ts' q0 hq0, hroot]
      by_cases e0 : q0 = c.root
      · rw [ite_eq_right (fun h => h e0), e0]
      · rw [ite_eq_left e0]
  · intro r hr
    have e : lca c (lnTree c s _ _ ts') (rStart c s) (T.par ts') = r := Option.some.inj hr
    rw [← e]
    refine ⟨hL.1, hL.2.1, hL.2.2.1, fun t ht _ => ?_⟩
    have e2 : ts' = t := Option.some.inj ht
    rw [← e2]; exact hL.2.2.2.2
  · intro R hR
    refine ⟨_, rfl, ?_⟩
    have := hL.2.2.2.1
    generalize lca c (lnTree c s (lev c s (T.par ts')) (T.par ts') ts') (rStart c s) (T.par ts') = L at this ⊢
    rw [hstR R hR] at this
    exact this

/-- KEY (`DFS_DELETION_PROOF.md` 5.6): `locateNext` hangs the least-`p` pending `C`-vertex under its
    W-parent at its W position, keeps GI, and only climbs the pass root -/
theorem KEY : ∀ s, KeyHyp T s → KeyOut T s (locateNext c s) := by
  intro s hk
  obtain ⟨π, K, hcase⟩ := kctx_of T s hk
  obtain ⟨ts', htv, hmin, hqP, hm, hcls⟩ := key_select T s π K
  rw [locateNext_lnState c s _ _ _ _ hm]
  obtain ⟨G, hrc⟩ := GI_ln T s π K hcase ts' htv hmin hqP hm hcls
  exact ⟨G, ⟨ts', rfl, htv⟩, rfl, rfl, rfl, ⟨_, rfl⟩, hrc⟩

end

end LNF.Reducible.DfsDel
