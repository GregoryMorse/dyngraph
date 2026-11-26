module

public import LNF.Reducible.DfsDeletionWalkGrp
public import LNF.Reducible.DfsDeletionSimDrive

public section

/-! The oracle walk is a target of the simulation (`DFS_DELETION_PROOF.md` Sections 3 and 6): `walkTgt`
    packages `J_W` (times from the walk tree's tour, kids and parents from the tree, the window end `c1`,
    the group points `g`/`e`, the frame points `gp`) with W1-W5. Theorem 1 then holds for it, and the
    final state of the deletion is `J_W` itself: its stamps are the walk's times, its parents the walk
    tree's parents, and its child lists the walk tree's kids. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsDel

universe u
variable {W : Type u} [DecidableEq W]

section
variable (c : Cfg W) (I : WIn W) (H : WHyp c I) (hd : Dense c I.a I.b) (n nb : Nat)
  (hN : I.b c.root - I.a c.root < n + 1) (hnb : I.cl.length ≤ nb)

local notation "𝒯" => walkTree c I (n + 1) nb

theorem timeOf_w (e : W × Bool) :
    timeOf ((𝒯).tp (I.a c.root)) ((𝒯).tq (I.a c.root)) e = wTime c I (n + 1) nb e := by
  obtain ⟨v, b⟩ := e
  cases b
  · simp only [timeOf, Bool.false_eq_true, ite_false]; exact tp_wt c I n nb v
  · simp only [timeOf, ite_true]; exact tq_wt c I n nb v

include H in
theorem x_notC (hxy : I.T0.pred c.y = some c.x) : inCW I c.x = false := by
  have hk := H.old.kidIn c.x c.y (H.old.attached c.y c.x hxy)
  cases h : inCW I c.x with
  | false => rfl
  | true => have := ((inCW_iff c I H c.x).mp h).1; omega

include H in
theorem notC_of_early (v : W) (h : I.a v < I.a c.y) : inCW I v = false := by
  cases hc : inCW I v with
  | false => rfl
  | true => have := ((inCW_iff c I H v).mp hc).1; omega

include H hd hN hnb in
/-- the oracle walk as a simulation target -/
@[expose] noncomputable def walkTgt (hxy : I.T0.pred c.y = some c.x) (hgsym : ∀ u v, u ∈ c.gpred v ↔ v ∈ c.gsucc u)
    (hlab : ∀ x y, c.lab x = c.lab y → x = y) (hwbud : sz I.a I.b c.root ≤ c.wbud) : Tgt c I where
  p := (𝒯).tp (I.a c.root)
  q := (𝒯).tq (I.a c.root)
  kids := (𝒯).kidsAt
  par := (𝒯).parAt
  c1 := wc1 c I n nb
  g := wg c I n nb
  e := we c I n nb
  gp := wgp c I n nb
  p_lt_q := RT.tp_lt _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  p_inj := RT.tp_inj _ _ (walkTree_span c I n nb H hd hN hnb)
  q_inj := RT.tq_inj _ _ (walkTree_span c I n nb H hd hN hnb)
  p_ne_q := RT.tp_ne_tq _ _ (walkTree_span c I n nb H hd hN hnb)
  lam := RT.lam _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  kids_iff := RT.kidsAt_iff _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  kids_nodup := RT.kidsAt_nodup _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  kids_sorted := RT.kidsAt_sorted _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  kid_in := RT.kidsAt_in _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  desc_kid := RT.desc_kidAt _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  top := RT.topAt _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  root_out := RT.root_outAt _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  anc_par := RT.anc_parAt _ _ (walkTree_nodup c I n nb H hd hN) (walkTree_span c I n nb H hd hN hnb)
  root_P := root_notC c I H
  root_lt := by
    have hr := H.old.rootAll c.y
    have hne : I.a c.root ≠ I.a c.y := fun h => H.y_root (H.old.ainj _ _ h).symm
    have := early_wt c I H hd n nb hN hnb (c.root, false)
      ((early_iff c I _).mpr ⟨root_notC c I H, by simp [timeOf]; omega⟩)
    rw [tp_wt]; simp [timeOf] at this; omega
  x_P := x_notC c I H hxy
  y_C := (inCW_iff c I H c.y).mpr ⟨Nat.le_refl _, Nat.le_refl _⟩
  par_P := w_par_P c I H hd n nb hN hnb
  kids_P := w_kids_P c I H hd n nb hN hnb
  C_sub := fun v w hv h1 h2 => w_C_sub c I H hd n nb hN hnb _ v w (Nat.lt_succ_self _) hv h1 h2
  p_le_a := fun v hv => by
    have := wt_le c I H hd n nb hN hnb (v, false) hv
    rw [tp_wt]; simpa [timeOf] using this
  q_le_b := fun v hv => by
    have := wt_le c I H hd n nb hN hnb (v, true) hv
    rw [tq_wt]; simpa [timeOf] using this
  early_p := fun v h => by
    have := early_wt c I H hd n nb hN hnb (v, false)
      ((early_iff c I _).mpr ⟨notC_of_early c I H v h, by simpa [timeOf] using h⟩)
    rw [tp_wt]; simpa [timeOf] using this
  early_q := fun v h => by
    have hab := H.old.ab v
    have := early_wt c I H hd n nb hN hnb (v, true)
      ((early_iff c I _).mpr ⟨notC_of_early c I H v (by omega), by simpa [timeOf] using h⟩)
    rw [tq_wt]; simpa [timeOf] using this
  p_early := fun v h => by
    rw [tp_wt] at h ⊢
    have := (wt_early c I H hd n nb hN hnb (v, false) h).2
    simpa [timeOf] using this
  q_early := fun v h => by
    rw [tq_wt] at h ⊢
    have := (wt_early c I H hd n nb hN hnb (v, true) h).2
    simpa [timeOf] using this
  late_p := fun v h => by
    rw [tp_wt] at h ⊢
    have := late_eq c I H hd n nb hN hnb (v, false) h
    simpa [timeOf] using this
  late_q := fun v h => by
    rw [tq_wt] at h ⊢
    have := late_eq c I H hd n nb hN hnb (v, true) h
    simpa [timeOf] using this
  C_win := fun z hz =>
    ⟨by rw [tp_wt]; exact late_ge c I H hd n nb hN hnb (z, false) (not_early c I _ (Or.inl hz)),
      by rw [tq_wt]; exact wC_le_c1 c I H hd n nb hN hnb (z, true) hz⟩
  c1_att := by
    obtain ⟨z, hz, he⟩ := c1_att c I H n nb
    exact ⟨z, hz, by rw [tq_wt]; exact he⟩
  order := fun e1 e2 h1 h2 hlt => by
    rw [timeOf_w, timeOf_w] at hlt
    exact walk_order c I H hd n nb hN hnb e1 e2 h1 h2 hlt
  g_rng := w_g_rng c I H hd n nb hN hnb
  g_anchor := w_g_anchor c I H hd n nb hN hnb
  g_inj := w_g_inj c I H hd n nb hN hnb
  g_x := w_g_x c I H hd n nb hN hnb hxy
  before_fin := w_before_fin c I H hd n nb hN hnb
  after_late := w_after_late c I H hd n nb hN hnb
  root_rng := w_root_rng c I H hd n nb hN hnb
  grp_lt := w_grp_lt c I H hd n nb hN hnb
  grp_first := w_grp_first c I H hd n nb hN hnb
  grp_least := w_grp_least c I H hd n nb hN hnb
  gp0 := fun z _ => w_gp0 c I n nb z
  gp_in := w_gp_in c I H hd n nb hN hnb
  gp_skip := w_gp_skip c I H hd n nb hN hnb
  gp_end := w_gp_end c I H hd n nb hN hnb
  wh := H
  xy := hxy
  gsym := hgsym
  lab_inj := hlab
  wbud_ok := hwbud

/-- **Theorem 1 for the oracle walk.** `delInit` succeeds and `delRun` ends in `J_W` (given the loop
    budgets). -/
theorem del_thm1 (hxy : I.T0.pred c.y = some c.x) (hgsym : ∀ u v, u ∈ c.gpred v ↔ v ∈ c.gsucc u)
    (hlab : ∀ x y, c.lab x = c.lab y → x = y) (hwbud : sz I.a I.b c.root ≤ c.wbud)
    (hbud : ∀ v, ((𝒯).kidsAt v).length < c.bud ∧ (c.gsucc v).length < c.bud) (Nf K : Nat)
    (hNf : ∀ v, (𝒯).tq (I.a c.root) v - (𝒯).tp (I.a c.root) v < Nf) (hK : I.a c.y ≤ K) (s : DS W)
    (O : OldS I s) :
    ∃ s1, delInit c s = some s1 ∧
      DFin (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud) (delRun c Nf K s1) :=
  thm1 (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud) hbud Nf K hNf hK s O

/-- the final state of a run ending as `DFin` is `J_W`: stamps, parents and child lists -/
theorem del_final (hxy : I.T0.pred c.y = some c.x) (hgsym : ∀ u v, u ∈ c.gpred v ↔ v ∈ c.gsucc u)
    (hlab : ∀ x y, c.lab x = c.lab y → x = y) (hwbud : sz I.a I.b c.root ≤ c.wbud) (s : DS W)
    (hF : DFin (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud) s) :
    (∀ v, s.pre v = wTime c I (n + 1) nb (v, false)) ∧ (∀ v, s.post v = wTime c I (n + 1) nb (v, true)) ∧
    (∀ v, v ≠ c.root → s.tr.pred v = some ((𝒯).parAt v)) ∧
    (∀ x, kidsOf c s.tr x = (𝒯).kidsAt x) := by
  obtain ⟨G, hvc, hts, _⟩ := hF
  have hpc : ∀ v, inCW I v = true → (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).p v < s.ts := by
    intro v hv
    have := (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).C_win v hv
    have := (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).p_lt_q v
    omega
  refine ⟨fun v => ?_, fun v => ?_, fun v hv => ?_, fun x => ?_⟩
  · rw [G.pre v, ← tp_wt]
    by_cases h : (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).p v < s.ts
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; exact ((walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).late_p v (by omega)).symm
  · rw [G.post v, ← tq_wt]
    by_cases h : (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).q v < s.ts
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]; exact ((walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).late_q v (by omega)).symm
  · cases hC : inCW I v with
    | false => rw [G.ppar v hC]; exact (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).par_P v hC hv
    | true => exact G.cpar v hC (hpc v hC)
  · cases hC : inCW I x with
    | false =>
      rw [G.plist x hC]
      apply List.filter_eq_self.mpr
      intro w _
      unfold plFilt
      cases hw : inCW I w with
      | false => simp
      | true => simp [hpc w hw]
    | true =>
      have hall : ∀ w ∈ kidsOf c s.tr x, (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).p w < s.ts := by
        intro w hw
        by_cases h : (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).p w < s.ts
        · exact h
        · exact hpc w (G.cstale x hC w hw (by omega))
      have hallT : ∀ w ∈ (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).kids x, (walkTgt c I H hd n nb hN hnb hxy hgsym hlab hwbud).p w < s.ts := by
        intro w hw
        exact hpc w (kidC c I H hd n nb hN hnb x w hC hw)
      have := G.clist x hC (hpc x hC)
      rw [List.filter_eq_self.mpr (fun w hw => by simpa using hall w hw),
        List.filter_eq_self.mpr (fun w hw => by simpa using hallT w hw)] at this
      exact this

end

end LNF.Reducible.DfsDel
