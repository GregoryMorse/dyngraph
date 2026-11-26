module

public import LNF.Reducible.DfsDeletionSimEnter

public section

/-! GI is preserved by the three entry modes of `dEnter` (`DFS_DELETION_PROOF.md` 5.2). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

section
variable (T : Tgt c I)

/-- the stamped entry of a fresh `P`-vertex -/
theorem GI_stampP (s : DS W) (H : GI T s) (u : W) (hu : inCW I u = false) (hp : T.p u = s.ts)
    (hc1 : s.ts ≤ T.c1) : GI T (stampIn u s) := by
  have hnp : ∀ v, v ≠ u → T.p v ≠ s.ts := fun v hv h => hv (T.p_inj _ _ (h.trans hp.symm))
  have hnq : ∀ v, T.q v ≠ s.ts := fun v h => T.p_ne_q u v (hp.trans h.symm)
  have huC : ∀ z, inCW I z = true → z ≠ u := fun z hz e => by rw [e, hu] at hz; exact absurd hz (by simp)
  refine {
    pre := ?_, post := ?_, revP := ?_, revQ := ?_, revA := ?_, revB := ?_, vc := ?_, visC := ?_,
    ppar := H.ppar, predC := H.predC, plist := ?_, cpar := ?_, clist := ?_, cstale := ?_, inv := H.inv,
    ts0 := ?_, tsle := ?_, ci0a := H.ci0a, ci0b := ?_, ci0c := ?_, ci1 := H.ci1, ci1a := ?_, ci1b := ?_,
    trig := H.trig, trigMin := H.trigMin, trigLast := ?_, pendPred := H.pendPred, pr := H.pr }
  · intro v
    show upd s.pre u s.ts v = if T.p v < s.ts + 1 then T.p v else I.a v
    unfold upd
    by_cases e : v = u
    · rw [e, hp]; simp
    · rw [ite_eq_right e, H.pre v]
      have := hnp v e
      by_cases h1 : T.p v < s.ts
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · intro v
    show s.post v = if T.q v < s.ts + 1 then T.q v else I.b v
    rw [H.post v]
    have := hnq v
    by_cases h1 : T.q v < s.ts
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · intro v hv
    change T.p v < s.ts + 1 at hv
    show updN s.rev s.ts u (T.p v) = v
    unfold updN
    by_cases e : v = u
    · rw [e, hp]; simp
    · rw [ite_eq_right (hnp v e)]; exact H.revP v (by have := hnp v e; omega)
  · intro v hv
    change T.q v < s.ts + 1 at hv
    show updN s.rev s.ts u (T.q v) = v
    unfold updN
    rw [ite_eq_right (hnq v)]; exact H.revQ v (by have := hnq v; omega)
  · intro v hv
    change s.ts + 1 ≤ I.a v at hv
    show updN s.rev s.ts u (I.a v) = v
    unfold updN
    rw [ite_eq_right (by omega)]; exact H.revA v (by omega)
  · intro v hv
    change s.ts + 1 ≤ I.b v at hv
    show updN s.rev s.ts u (I.b v) = v
    unfold updN
    rw [ite_eq_right (by omega)]; exact H.revB v (by omega)
  · intro z
    show z ∈ s.vc ↔ inCW I z = true ∧ s.ts + 1 ≤ T.p z
    rw [H.vc z]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by have := hnp z (huC z h1); omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · intro z hz
    show z ∈ u :: s.vis ↔ T.p z < s.ts + 1
    rw [List.mem_cons, H.visC z hz]
    have := hnp z (huC z hz)
    constructor
    · rintro (e | h)
      · exact absurd e (huC z hz)
      · omega
    · intro h; right; omega
  · intro x hx
    show kidsOf c s.tr x = (T.kids x).filter (plFilt T (stampIn u s))
    rw [H.plist x hx]
    apply List.filter_congr
    intro w _
    show (!inCW I w || decide (T.p w < s.ts) || (decide (s.trig = some w) && decide (w ∈ s.vc))) =
      (!inCW I w || decide (T.p w < s.ts + 1) || (decide (s.trig = some w) && decide (w ∈ s.vc)))
    by_cases e : w = u
    · rw [e, hu]; simp
    · rw [dec_lt_succ _ _ (hnp w e)]
  · intro z hz hpz
    change T.p z < s.ts + 1 at hpz
    exact H.cpar z hz (by have := hnp z (huC z hz); omega)
  · intro z hz hpz
    change T.p z < s.ts + 1 at hpz
    have hpz' : T.p z < s.ts := by have := hnp z (huC z hz); omega
    show (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts + 1)) =
      (T.kids z).filter (fun w => decide (T.p w < s.ts + 1))
    have hu1 : u ∉ kidsOf c s.tr z := fun m => P_not_in_C T s H z u hz hu m
    have hu2 : u ∉ T.kids z := by
      intro m
      have := T.kid_in z u m
      have := T.C_sub z u hz (Nat.le_of_lt this.1) (Nat.le_of_lt this.2)
      rw [hu] at this; exact absurd this (by simp)
    have e1 : (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts + 1)) =
        (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts)) :=
      List.filter_congr (fun w hw => dec_lt_succ _ _ (hnp w (fun e => hu1 (e ▸ hw))))
    have e2 : (T.kids z).filter (fun w => decide (T.p w < s.ts + 1)) =
        (T.kids z).filter (fun w => decide (T.p w < s.ts)) :=
      List.filter_congr (fun w hw => dec_lt_succ _ _ (hnp w (fun e => hu2 (e ▸ hw))))
    rw [e1, e2]
    exact H.clist z hz hpz'
  · intro z hz w hw h
    change s.ts + 1 ≤ T.p w at h
    exact H.cstale z hz w hw (by omega)
  · show I.a c.y ≤ s.ts + 1; have := H.ts0; omega
  · show s.ts + 1 ≤ T.c1 + 1; omega
  · show s.ci0 ≤ s.ts + 1; have := H.ci0b; omega
  · intro v hv
    change T.q v < s.ts + 1 at hv
    exact H.ci0c v (by have := hnq v; omega)
  · intro h
    change s.ts + 1 ≤ T.c1 at h
    exact H.ci1a (by omega)
  · intro h
    have := H.ci1b h
    show s.ts + 1 = T.c1 + 1; omega
  · intro t ht htv
    obtain ⟨h1, h2⟩ := H.trigLast t ht htv
    refine ⟨by show T.p t < s.ts + 1; omega, fun t' h1' h2' h3' => ?_⟩
    change T.p t' < s.ts + 1 at h3'
    exact h2 t' h1' h2' (by have := hnp t' (huC t' h1'); omega)

/-- the resume entry of an ancestor of `y`: only `vis` changes -/
theorem GI_resume (s : DS W) (H : GI T s) (u : W) (hu : inCW I u = false) :
    GI T { s with vis := u :: s.vis } := by
  have huC : ∀ z, inCW I z = true → z ≠ u := fun z hz e => by rw [e, hu] at hz; exact absurd hz (by simp)
  refine {
    pre := H.pre, post := H.post, revP := H.revP, revQ := H.revQ, revA := H.revA, revB := H.revB,
    vc := H.vc, visC := ?_,
    ppar := H.ppar, predC := H.predC, plist := H.plist, cpar := H.cpar, clist := H.clist, cstale := H.cstale,
    inv := H.inv, ts0 := H.ts0, tsle := H.tsle, ci0a := H.ci0a, ci0b := H.ci0b, ci0c := H.ci0c,
    ci1 := H.ci1, ci1a := H.ci1a, ci1b := H.ci1b, trig := H.trig, trigMin := H.trigMin,
    trigLast := H.trigLast, pendPred := H.pendPred, pr := H.pr }
  intro z hz
  show z ∈ u :: s.vis ↔ T.p z < s.ts
  rw [List.mem_cons, H.visC z hz]
  constructor
  · rintro (e | h)
    · exact absurd e (huC z hz)
    · exact h
  · intro h; exact Or.inr h

/-- the stamped entry of a fresh `C`-vertex, with the list cleared -/
theorem GI_enterC (s : DS W) (H : GI T s) (u : W) (hu : inCW I u = true) (hp : T.p u = s.ts)
    (hpar : s.tr.pred u = some (T.par u))
    (hbr : inCW I (T.par u) = false → s.trig = some u)
    (hpl : inCW I (T.par u) = true →
      (kidsOf c s.tr (T.par u)).filter (fun w => decide (T.p w ≤ s.ts)) =
        (T.kids (T.par u)).filter (fun w => decide (T.p w ≤ s.ts))) :
    GI T (enterC c u s) := by
  have hnp : ∀ v, v ≠ u → T.p v ≠ s.ts := fun v hv h => hv (T.p_inj _ _ (h.trans hp.symm))
  have hnq : ∀ v, T.q v ≠ s.ts := fun v h => T.p_ne_q u v (hp.trans h.symm)
  have hur : u ≠ c.root := T.C_ne_root u hu
  have hvc : u ∈ s.vc := (H.vc u).mpr ⟨hu, by omega⟩
  have hc1 : s.ts < T.c1 := by have := C_le_c1 T u hu; omega
  have fr := clearLoop_frame c u hur (s.tr.succ u).length 0 s.tr
  have hself : u ∉ kidsOf c s.tr u := by
    intro m
    have h1 := H.inv.1.pred u u m
    rw [hpar] at h1
    have := T.par_in u hur
    rw [Option.some.inj h1] at this; omega
  have hfl := fresh_list T s H u hu hp hpar
  -- the cleared list's vertices are unentered `C`-vertices
  have hkC : ∀ w, w ∈ kidsOf c s.tr u → inCW I w = true := by
    intro w hw
    cases h : inCW I w with
    | true => rfl
    | false => exact (P_not_in_C T s H u w hu h hw).elim
  refine {
    pre := ?_, post := ?_, revP := ?_, revQ := ?_, revA := ?_, revB := ?_, vc := ?_, visC := ?_,
    ppar := ?_, predC := ?_, plist := ?_, cpar := ?_, clist := ?_, cstale := ?_, inv := ?_,
    ts0 := ?_, tsle := ?_, ci0a := H.ci0a, ci0b := ?_, ci0c := ?_, ci1 := H.ci1, ci1a := ?_, ci1b := ?_,
    trig := H.trig, trigMin := ?_, trigLast := ?_, pendPred := ?_, pr := ?_ }
  · intro v
    show upd s.pre u s.ts v = if T.p v < s.ts + 1 then T.p v else I.a v
    unfold upd
    by_cases e : v = u
    · rw [e, hp]; simp
    · rw [ite_eq_right e, H.pre v]
      have := hnp v e
      by_cases h1 : T.p v < s.ts
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · intro v
    show s.post v = if T.q v < s.ts + 1 then T.q v else I.b v
    rw [H.post v]
    have := hnq v
    by_cases h1 : T.q v < s.ts
    · rw [ite_eq_left h1, ite_eq_left (by omega)]
    · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · intro v hv
    change T.p v < s.ts + 1 at hv
    show updN s.rev s.ts u (T.p v) = v
    unfold updN
    by_cases e : v = u
    · rw [e, hp]; simp
    · rw [ite_eq_right (hnp v e)]; exact H.revP v (by have := hnp v e; omega)
  · intro v hv
    change T.q v < s.ts + 1 at hv
    show updN s.rev s.ts u (T.q v) = v
    unfold updN
    rw [ite_eq_right (hnq v)]; exact H.revQ v (by have := hnq v; omega)
  · intro v hv
    change s.ts + 1 ≤ I.a v at hv
    show updN s.rev s.ts u (I.a v) = v
    unfold updN
    rw [ite_eq_right (by omega)]; exact H.revA v (by omega)
  · intro v hv
    change s.ts + 1 ≤ I.b v at hv
    show updN s.rev s.ts u (I.b v) = v
    unfold updN
    rw [ite_eq_right (by omega)]; exact H.revB v (by omega)
  · intro z
    show z ∈ s.vc.filter (fun w => decide (w ≠ u)) ↔ inCW I z = true ∧ s.ts + 1 ≤ T.p z
    rw [List.mem_filter, H.vc z]
    by_cases e : z = u
    · rw [e]; simp; omega
    · have := hnp z e
      simp only [e, ne_eq, not_false_eq_true, decide_true, and_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  · intro z hz
    show z ∈ u :: s.vis ↔ T.p z < s.ts + 1
    rw [List.mem_cons]
    by_cases e : z = u
    · rw [e, hp]; simp
    · rw [H.visC z hz]
      have := hnp z e
      constructor
      · rintro (e' | h)
        · exact absurd e' e
        · omega
      · intro h; right; omega
  · intro v hv
    show (clearLoop c u (s.tr.succ u).length 0 s.tr).pred v = I.T0.pred v
    rw [fr.2.2 v (fun m => P_not_in_C T s H u v hu hv m)]
    exact H.ppar v hv
  · intro v z h hz
    change (clearLoop c u (s.tr.succ u).length 0 s.tr).pred v = some z at h
    by_cases hm : v ∈ kidsOf c s.tr u
    · exact hkC v hm
    · rw [fr.2.2 v hm] at h; exact H.predC v z h hz
  · intro x hx
    have hxu : x ≠ u := fun e => by rw [e, hu] at hx; exact absurd hx (by simp)
    show kidsOf c (clearLoop c u (s.tr.succ u).length 0 s.tr) x = (T.kids x).filter (plFilt T (enterC c u s))
    rw [fr.1 x hxu, H.plist x hx]
    apply List.filter_congr
    intro w hw
    show (!inCW I w || decide (T.p w < s.ts) || (decide (s.trig = some w) && decide (w ∈ s.vc))) =
      (!inCW I w || decide (T.p w < s.ts + 1) ||
        (decide (s.trig = some w) && decide (w ∈ s.vc.filter (fun w => decide (w ≠ u)))))
    by_cases e : w = u
    · rw [e] at hw ⊢
      have hpu : T.par u = x := T.par_of_kid x u hw
      have ht := hbr (by rw [hpu]; exact hx)
      simp [ht, hvc, hu, hp]
    · rw [dec_lt_succ _ _ (hnp w e)]
      have : (w ∈ s.vc.filter (fun w => decide (w ≠ u))) ↔ w ∈ s.vc := by
        rw [List.mem_filter]; simp [e]
      simp only [this]
  · intro z hz hpz
    change T.p z < s.ts + 1 at hpz
    show (clearLoop c u (s.tr.succ u).length 0 s.tr).pred z = some (T.par z)
    by_cases e : z = u
    · rw [e, fr.2.2 u hself]; exact hpar
    · have hpz' : T.p z < s.ts := by have := hnp z e; omega
      have hzm : z ∉ kidsOf c s.tr u := fun m => by have := hfl z m; omega
      rw [fr.2.2 z hzm]; exact H.cpar z hz hpz'
  · intro z hz hpz
    change T.p z < s.ts + 1 at hpz
    show (kidsOf c (clearLoop c u (s.tr.succ u).length 0 s.tr) z).filter (fun w => decide (T.p w < s.ts + 1)) =
      (T.kids z).filter (fun w => decide (T.p w < s.ts + 1))
    by_cases e : z = u
    · rw [e]
      have l1 : (kidsOf c (clearLoop c u (s.tr.succ u).length 0 s.tr) u).filter
          (fun w => decide (T.p w < s.ts + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        have := hfl w (fr.2.1 w hw)
        simp; omega
      have l2 : (T.kids u).filter (fun w => decide (T.p w < s.ts + 1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro w hw
        have := T.kid_in u w hw
        simp; omega
      rw [l1, l2]
    · rw [fr.1 z e]
      by_cases hz' : z = T.par u
      · have h := hpl (by rw [← hz']; exact hz)
        rw [← hz'] at h
        have e1 : (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts + 1)) =
            (kidsOf c s.tr z).filter (fun w => decide (T.p w ≤ s.ts)) :=
          List.filter_congr (fun w _ => by simp only [decide_eq_decide]; omega)
        have e2 : (T.kids z).filter (fun w => decide (T.p w < s.ts + 1)) =
            (T.kids z).filter (fun w => decide (T.p w ≤ s.ts)) :=
          List.filter_congr (fun w _ => by simp only [decide_eq_decide]; omega)
        rw [e1, e2]; exact h
      · have hpz' : T.p z < s.ts := by have := hnp z e; omega
        have hu1 : u ∉ kidsOf c s.tr z := by
          intro m
          have := H.inv.1.pred z u m
          rw [hpar] at this
          exact hz' (Option.some.inj this).symm
        have hu2 : u ∉ T.kids z := fun m => hz' (T.par_of_kid z u m).symm
        have e1 : (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts + 1)) =
            (kidsOf c s.tr z).filter (fun w => decide (T.p w < s.ts)) :=
          List.filter_congr (fun w hw => dec_lt_succ _ _ (hnp w (fun e => hu1 (e ▸ hw))))
        have e2 : (T.kids z).filter (fun w => decide (T.p w < s.ts + 1)) =
            (T.kids z).filter (fun w => decide (T.p w < s.ts)) :=
          List.filter_congr (fun w hw => dec_lt_succ _ _ (hnp w (fun e => hu2 (e ▸ hw))))
        rw [e1, e2]
        exact H.clist z hz hpz'
  · intro z hz w hw h
    change s.ts + 1 ≤ T.p w at h
    change w ∈ kidsOf c (clearLoop c u (s.tr.succ u).length 0 s.tr) z at hw
    by_cases e : z = u
    · rw [e] at hw; rw [e] at hz; exact H.cstale u hz w (fr.2.1 w hw) (by omega)
    · rw [fr.1 z e] at hw; exact H.cstale z hz w hw (by omega)
  · have := dEnter_inv c u s H.inv
    rw [dEnter_C c u s hvc] at this
    exact this
  · show I.a c.y ≤ s.ts + 1; have := H.ts0; omega
  · show s.ts + 1 ≤ T.c1 + 1; omega
  · show s.ci0 ≤ s.ts + 1; have := H.ci0b; omega
  · intro v hv
    change T.q v < s.ts + 1 at hv
    exact H.ci0c v (by have := hnq v; omega)
  · intro h
    exact H.ci1a (by omega)
  · intro h
    have := H.ci1a (by omega)
    change s.ci1 = some T.c1 at h
    rw [this] at h; exact absurd h (by simp)
  · intro t ht htv z hz
    change t ∈ s.vc.filter (fun w => decide (w ≠ u)) at htv
    change z ∈ s.vc.filter (fun w => decide (w ≠ u)) at hz
    exact H.trigMin t ht (List.mem_filter.mp htv).1 z (List.mem_filter.mp hz).1
  · intro t ht htv
    change s.trig = some t at ht
    change t ∉ s.vc.filter (fun w => decide (w ≠ u)) at htv
    by_cases htu : t = u
    · rw [htu]
      refine ⟨by show T.p u < s.ts + 1; omega, fun t' _ _ h3 => ?_⟩
      change T.p t' < s.ts + 1 at h3
      omega
    · have htv' : t ∉ s.vc := fun m => htv (List.mem_filter.mpr ⟨m, by simp [htu]⟩)
      obtain ⟨h1, h2⟩ := H.trigLast t ht htv'
      refine ⟨by show T.p t < s.ts + 1; omega, fun t' h1' h2' h3' => ?_⟩
      change T.p t' < s.ts + 1 at h3'
      by_cases e : t' = u
      · rw [e] at h2'
        have := hbr h2'
        rw [ht] at this
        exact absurd (Option.some.inj this) htu
      · exact h2 t' h1' h2' (by have := hnp t' e; omega)
  · intro t ht htv
    change s.trig = some t at ht
    change t ∈ s.vc.filter (fun w => decide (w ≠ u)) at htv
    have htv' := (List.mem_filter.mp htv).1
    show (clearLoop c u (s.tr.succ u).length 0 s.tr).pred t = some (T.par t)
    have hpt := H.pendPred t ht htv'
    have ht0P := (H.trig t ht).2
    have hm : t ∉ kidsOf c s.tr u := by
      intro m
      have := H.inv.1.pred u t m
      rw [hpt] at this
      rw [Option.some.inj this, hu] at ht0P
      exact absurd ht0P (by simp)
    rw [fr.2.2 t hm]; exact hpt
  · intro r hr
    obtain ⟨h1, h2, h3, h4⟩ := H.pr r hr
    refine ⟨h1, h2, h3, fun t ht htv => h4 t ht ?_⟩
    change t ∈ s.vc.filter (fun w => decide (w ≠ u)) at htv
    exact (List.mem_filter.mp htv).1

end

end LNF.Reducible.DfsDel
