module

public import LNF.Reducible.DfsDeletionSimKeyA

public section

/-! KEY Step 3: the values of `lev` (`DFS_DELETION_PROOF.md` 5.6). With nothing pending and `tgt` read at
    `θ = pre(tgt)`:
    * class (a), right after the block of `tp`: `lev(par tp) = ts`;
    * class (a), at the window start: `lev(x) = c0 = ts`;
    * class (b) (path kid `c'`, the last before-kid): `lev(q) = b(c') + 1`;
    * class (c) (no before-kids): `lev(q) = a(q) + 1`.
    For classes (b)/(c) both values come from one `P`-event, the anchor, read in `J` and in `W`. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W] {c : Cfg W} {I : WIn W}

/-- the vertex whose `pre` bounds the kids read by `lev` (the OLD trigger, or `y`) -/
@[expose] def levTgt (c : Cfg W) (s : DS W) : Nat := s.pre (match s.trig with | none => c.y | some t => t)

theorem lev_eq_of (c : Cfg W) (s : DS W) (q : W) (V : Nat) (h1 : s.pre q + 1 ≤ V)
    (h2 : ∀ w ∈ kidsOf c s.tr q, s.pre w ≤ levTgt c s → s.post w + 1 ≤ V)
    (h3 : s.pre q + 1 = V ∨ ∃ w ∈ kidsOf c s.tr q, s.pre w ≤ levTgt c s ∧ s.post w + 1 = V) :
    lev c s q = V := by
  have hle : maxOr (((kidsOf c s.tr q).filter (fun v => decide (s.pre v ≤ levTgt c s))).map s.post) (s.pre q) + 1 ≤ V := by
    have := maxOr_le (((kidsOf c s.tr q).filter (fun v => decide (s.pre v ≤ levTgt c s))).map s.post) (s.pre q) (V - 1)
      (fun x hx => by
        obtain ⟨w, hw, e⟩ := List.mem_map.mp hx
        obtain ⟨hw1, hw2⟩ := List.mem_filter.mp hw
        have := h2 w hw1 (by simpa using hw2)
        omega) (by omega)
    omega
  have hge : V ≤ max (s.pre q + 1)
      (maxOr (((kidsOf c s.tr q).filter (fun v => decide (s.pre v ≤ levTgt c s))).map s.post) (s.pre q) + 1) := by
    rcases h3 with h | ⟨w, hw, hw1, hw2⟩
    · omega
    · have := le_maxOr (((kidsOf c s.tr q).filter (fun v => decide (s.pre v ≤ levTgt c s))).map s.post) (s.pre q)
        (s.post w) (List.mem_map.mpr ⟨w, List.mem_filter.mpr ⟨hw, by simpa using hw1⟩, rfl⟩)
      omega
  show max (s.pre q + 1)
    (maxOr (((kidsOf c s.tr q).filter (fun v => decide (s.pre v ≤ levTgt c s))).map s.post) (s.pre q) + 1) = V
  omega

section
variable (T : Tgt c I)

/-- with nothing pending, a `C`-vertex entered after `ts` is in no `P`-list -/
theorem plist_C_late (s : DS W) (H : GI T s) (hnp : ∀ t, s.trig = some t → t ∉ s.vc) (x : W)
    (hx : inCW I x = false) (w : W) (hw : w ∈ kidsOf c s.tr x) (hC : inCW I w = true) : T.p w < s.ts := by
  obtain ⟨_, hf⟩ := (tree_mem T x hx s H w).mp hw
  unfold plFilt at hf
  by_cases h : T.p w < s.ts
  · exact h
  · exfalso
    by_cases ht : s.trig = some w
    · have hwv : w ∈ s.vc := (H.vc w).mpr ⟨hC, by omega⟩
      exact hnp w ht hwv
    · simp [hC, h, ht] at hf

/-- class (a) right after the block of `tp`: `lev(par tp) = ts` -/
theorem lev_aR (s : DS W) (H : GI T s) (tp : W) (ht : s.trig = some tp) (hts : s.ts = T.q tp + 1)
    (hnp : ∀ t, s.trig = some t → t ∉ s.vc) : lev c s (T.par tp) = s.ts := by
  obtain ⟨htC, hpP⟩ := H.trig tp ht
  have hr := T.C_ne_root tp htC
  have hk := T.kid_par tp hr
  have hin := T.kid_in _ _ hk
  have hq := T.p_lt_q tp
  have hθ : levTgt c s = T.p tp := by
    unfold levTgt; rw [ht]; simp only; rw [H.pre tp, ite_eq_left (by omega)]
  have hpq : s.pre (T.par tp) = T.p (T.par tp) := by rw [H.pre, ite_eq_left (by omega)]
  apply lev_eq_of c s _ s.ts (by rw [hpq]; omega)
  · intro w hw hpw
    rw [hθ] at hpw
    obtain ⟨hwK, hf⟩ := (tree_mem T _ hpP s H w).mp hw
    by_cases hlt : T.p w < s.ts
    · rw [H.pre w, ite_eq_left hlt] at hpw
      by_cases e : w = tp
      · rw [e, H.post tp, ite_eq_left (by omega)]; omega
      · have hne : T.p w ≠ T.p tp := fun h => e (T.p_inj _ _ h)
        have := T.sib _ w tp hwK hk (by omega)
        rw [H.post w, ite_eq_left (by omega)]; omega
    · exfalso
      rw [H.pre w, ite_eq_right hlt] at hpw
      have hwP : inCW I w = false := by
        cases hC : inCW I w with
        | false => rfl
        | true => exact absurd (plist_C_late T s H hnp _ hpP w hw hC) hlt
      have := T.p_le_a w hwP
      omega
  · right
    refine ⟨tp, (tree_mem T _ hpP s H tp).mpr ⟨hk, by unfold plFilt; simp [show T.p tp < s.ts by omega]⟩,
      by rw [hθ, H.pre tp, ite_eq_left (by omega)]; exact Nat.le_refl _,
      by rw [H.post tp, ite_eq_left (by omega)]; omega⟩

/-- class (a) at the window start: `lev(x) = c0` -/
theorem lev_aI (s : DS W) (H : GI T s) (ht : s.trig = none) (hts : s.ts = I.a c.y) :
    lev c s c.x = s.ts := by
  have hg := T.g_rng c.x T.x_P
  rw [T.g_x] at hg
  have hyC := T.y_C
  have hpy := (T.C_win c.y hyC).1
  have hθ : levTgt c s = I.a c.y := by
    unfold levTgt; rw [ht]; simp only; rw [H.pre c.y, ite_eq_right (by omega)]
  have hpx : s.pre c.x = T.p c.x := by rw [H.pre, ite_eq_left (by omega)]
  have hnp : ∀ t, s.trig = some t → t ∉ s.vc := fun t h => by rw [ht] at h; exact absurd h (by simp)
  apply lev_eq_of c s _ s.ts (by rw [hpx]; omega)
  · intro w hw hpw
    rw [hθ] at hpw
    obtain ⟨hwK, _⟩ := (tree_mem T _ T.x_P s H w).mp hw
    have hwP : inCW I w = false := by
      cases hC : inCW I w with
      | false => rfl
      | true => have := plist_C_late T s H hnp _ T.x_P w hw hC; have := (T.C_win w hC).1; omega
    by_cases ha : I.a w < I.a c.y
    · have hpw' := T.early_p w ha
      have hb := T.before_fin c.x w T.x_P hwK hwP ha
      rw [T.g_x] at hb
      rw [H.post w, ite_eq_left (by omega)]; omega
    · exfalso
      have hla := T.after_late c.x w T.x_P hwK hwP (by omega)
      have := T.p_le_a w hwP
      rw [H.pre w, ite_eq_right (by omega)] at hpw
      have e : w = c.y := T.wh.old.ainj w c.y (by omega)
      rw [e, hyC] at hwP; exact absurd hwP (by simp)
  · rcases T.g_anchor c.x T.x_P with ⟨h1, _⟩ | ⟨c', hc', hcP, hca, hcg, _⟩
    · left; rw [hpx]; rw [T.g_x] at h1; omega
    · right
      rw [T.g_x] at hcg
      have hpc := T.early_p c' hca
      refine ⟨c', (tree_mem T _ T.x_P s H c').mpr ⟨hc', by unfold plFilt; simp [hcP]⟩, ?_, ?_⟩
      · rw [hθ, H.pre c', ite_eq_left (by have := T.p_lt_q c'; omega)]; omega
      · rw [H.post c', ite_eq_left (by omega)]; omega

/-- a `P`-list with nothing pending and the group loop not yet started holds only `P`-vertices -/
theorem plist_P (s : DS W) (H : GI T s) (hnp : ∀ t, s.trig = some t → t ∉ s.vc) (q : W)
    (hq : inCW I q = false) (hg : s.ts < T.g q) (w : W) (hw : w ∈ kidsOf c s.tr q) : inCW I w = false := by
  cases hC : inCW I w with
  | false => rfl
  | true =>
    have h1 := plist_C_late T s H hnp q hq w hw hC
    have hwK := ((tree_mem T q hq s H w).mp hw).1
    have := (T.root_rng q w hq hwK hC).1
    omega

/-- the anchor of a class (b)/(c) candidate: a `P`-event read at `g q - 1` in `W` and at `lev q - 1` in `J` -/
theorem anchor_bc (s : DS W) (H : GI T s) (hnp : ∀ t, s.trig = some t → t ∉ s.vc)
    (hθ1 : I.a c.y ≤ levTgt c s) (hθ2 : levTgt c s ≤ s.ts) (q : W) (hq : inCW I q = false)
    (hgt : s.ts < T.g q) (he : s.ts < T.e q) :
    ∃ e : W × Bool, inCW I e.1 = false ∧ timeOf T.p T.q e + 1 = T.g q ∧
      lev c s q = timeOf I.a I.b e + 1 ∧ (e.2 = true → e.1 ∈ T.kids q) ∧ (e.2 = false → e.1 = q) := by
  have hr := T.g_rng q hq
  rcases T.g_anchor q hq with ⟨hg1, hnb⟩ | ⟨c', hc', hcP, hca, hcg, hlast⟩
  · -- class (c): no before-kids
    refine ⟨(q, false), hq, by simp [timeOf]; omega, ?_, fun h => absurd h (by simp), fun _ => rfl⟩
    show lev c s q = I.a q + 1
    have hpa := T.p_le_a q hq
    have hpq : s.pre q = I.a q := by rw [H.pre, ite_eq_right (by omega)]
    apply lev_eq_of c s q _ (by omega)
    · intro w hw hpw
      exfalso
      have hwP := plist_P T s H hnp q hq hgt w hw
      have hwK := ((tree_mem T q hq s H w).mp hw).1
      have := (T.kid_in q w hwK).1
      have := T.p_le_a w hwP
      rw [H.pre w, ite_eq_right (by omega)] at hpw
      omega
    · left; rw [hpq]
  · -- class (b): the path kid `c'`, the last before-kid
    have hpc := T.early_p c' hca
    have hcin := T.kid_in q c' hc'
    have hab := T.wh.old.ab c'
    have hqb := T.q_le_b c' hcP
    refine ⟨(c', true), hcP, by simp [timeOf]; omega, ?_, fun _ => hc', fun h => absurd h (by simp)⟩
    show lev c s q = I.b c' + 1
    have hpq : s.pre q = T.p q := by rw [H.pre, ite_eq_left (by omega)]
    apply lev_eq_of c s q _ (by rw [hpq]; omega)
    · intro w hw hpw
      have hwP := plist_P T s H hnp q hq hgt w hw
      have hwK := ((tree_mem T q hq s H w).mp hw).1
      by_cases ha : I.a w < I.a c.y
      · have hpw' := T.early_p w ha
        have hlw := hlast w hwK hwP ha
        by_cases e : w = c'
        · rw [e, H.post c']
          by_cases h : T.q c' < s.ts
          · rw [ite_eq_left h]; omega
          · rw [ite_eq_right h]; exact Nat.le_refl _
        · have hne : I.a w ≠ I.a c' := fun h => e (T.wh.old.ainj _ _ h)
          have hsib := T.sib q w c' hwK hc' (by omega)
          rw [H.post w]
          by_cases h : T.q w < s.ts
          · rw [ite_eq_left h]; omega
          · rw [ite_eq_right h]
            have := T.order (w, true) (c', false) hwP hcP (by simp [timeOf]; omega)
            simp [timeOf] at this
            omega
      · exfalso
        have hla := T.after_late q w hq hwK hwP (by omega)
        have := T.p_le_a w hwP
        rw [H.pre w, ite_eq_right (by omega)] at hpw
        omega
    · right
      refine ⟨c', (tree_mem T q hq s H c').mpr ⟨hc', by unfold plFilt; simp [hcP]⟩, ?_, ?_⟩
      · rw [H.pre c', ite_eq_left (by omega)]; omega
      · rw [H.post c', ite_eq_right (by omega)]

end

end LNF.Reducible.DfsDel
