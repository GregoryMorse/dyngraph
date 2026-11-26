module

public import LNF.Reducible.DfsInsertionNest
import LNF.Reducible.DfsInsertionPsi
public import LNF.Reducible.DfsInsertionPar

public section

/-! The nesting invariants `FN`/`CN` along the phase-2 recursion (tree and graph folds). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem childStep_tree_call (c : Cfg W) (rec : W → PState W → PState W) (u v : W) (p : PState W)
    (h : (overlap c p.s v && decide (v ∉ p.s.vis)) = true) :
    childStep c rec false u v p = rec v p := by
  unfold childStep
  simp only [Bool.false_eq_true, ite_false]
  rw [if_pos h]

theorem childStep_tree_skip (c : Cfg W) (rec : W → PState W → PState W) (u v : W) (p : PState W)
    (h : ¬ (overlap c p.s v && decide (v ∉ p.s.vis)) = true) :
    childStep c rec false u v p = p := by
  unfold childStep
  simp only [Bool.false_eq_true, ite_false]
  rw [if_neg h]

theorem fn_refl (p : PState W) (u : W) : FN p p u :=
  ⟨fun z hz => absurd hz.1 hz.2,
    ⟨fun v _ hv => absurd hv.1 hv.2, fun v _ _ hv => absurd hv.1 hv.2⟩⟩

/-- what a finished call leaves behind -/
@[expose] def CallOut (b : W → Nat) (p : PState W) (u : W) (q : PState W) : Prop :=
  CN p q u ∧ q.par u = p.par u ∧ q.s.pre u = p.s.ts ∧
    ((u, true) ∈ q.s.log ∨ q.s.chi < b u) ∧ (b u ≤ p.s.chi → (u, true) ∈ q.s.log)

/-- fold-level invariant of the frame `u` (snapshot `p2`, current `acc`) -/
structure NFI (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) (g : Bool) (u : W)
    (p2 acc : PState W) (lo : Nat) : Prop where
  fn : FN p2 acc u
  rel : Rel c.c0 p2 acc
  ph : Ph2 c a b par0 y acc
  gv : GsVis acc
  pi3 : PI3 c.root par0 acc
  pfix : PFix p2 acc
  hu : u ∈ p2.s.vis
  stamped : g = true → ∀ v, Ent p2 acc v → acc.par v = some u → (v, true) ∈ acc.s.log
  tree : g = false → (∀ k, p2.par k = some u → k ∉ acc.s.vis → acc.par k = some u) ∧
    ∀ v, Ent p2 acc v →
    acc.par v = some u → a v ≤ lo ∧ par0 v = some u ∧ ((v, true) ∈ acc.s.log ∨ acc.s.chi < b v)


theorem pi3_pull (c : Cfg W) (par0 : W → Option W) (acc : PState W) (u v : W)
    (h : PI3 c.root par0 acc) : PI3 c.root par0 (pull acc u v) := by
  intro x w m nv
  replace m : setPar acc.par v u x = some w := m
  unfold setPar at m
  by_cases e : x = v
  · right; right; subst e; exact List.mem_cons_self
  · simp only [e, ite_false] at m
    rcases h x w m nv with r | r | r
    · exact Or.inl r
    · exact Or.inr (Or.inl r)
    · exact Or.inr (Or.inr (List.mem_cons_of_mem _ r))

theorem step_nest (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ihN : ∀ (v : W) (q : PState W), Ph2 c a b par0 y q → CallOk c q v → PI3 c.root par0 q →
      cnt c q ≤ n → CallOut b q v (visit c n v q))
    (g : Bool) (u : W) (p2 : PState W) (v : W)
    (hv1 : g = false → p2.par v = some u) (hv0 : g = false → par0 v = some u)
    (lo : Nat) (acc : PState W) (hlo : g = false → v ∉ acc.s.vis → lo ≤ a v)
    (hI : NFI c a b par0 y g u p2 acc lo) (hc : cnt c acc ≤ n) :
    ∃ lo', (lo' = lo ∨ (v ∉ acc.s.vis ∧ lo' = a v)) ∧
      NFI c a b par0 y g u p2 (childStep c (visit c n) g u v acc) lo' ∧
      cnt c (childStep c (visit c n) g u v acc) ≤ n ∧
      (∀ z ∈ acc.s.vis, z ∈ (childStep c (visit c n) g u v acc).s.vis) := by
  have O := C.old
  have uacc : u ∈ acc.s.vis := hI.rel.2.1 u hI.hu
  have ihV := visit_psi c a b par0 x y r C ancx
  cases g with
  | false =>
    by_cases hcn : (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true
    · have hnv : v ∉ acc.s.vis := by simpa using (Bool.and_eq_true_iff.mp hcn).2
      have hov : overlap c acc.s v = true := (Bool.and_eq_true_iff.mp hcn).1
      obtain ⟨hpar2, hthr⟩ := hI.tree rfl
      have hpv : acc.par v = some u := hpar2 v (hv1 rfl) hnv
      have hCall : CallOk c acc v :=
        ⟨hnv, hov, fun w hw => by rw [hpv] at hw; cases hw; exact uacc,
          fun g' m _ => hI.gv g' m⟩
      obtain ⟨hD, hGv⟩ := ihV n v acc hI.ph hCall hc
      have out := ihN v acc hI.ph hCall hI.pi3 hc
      have rel := visit_rel c n v acc hI.ph.1.1 hnv
      obtain ⟨s1, s2, s3⟩ := visit_tree_stable c n v acc hI.gv hnv
      have hlov := hlo rfl hnv
      have hpreV : acc.s.pre v = a v := (hI.ph.2.1 v hnv).1
      have hovv : acc.s.pre v ≤ acc.s.chi := by
        have := (Bool.and_eq_true_iff.mp hov).1
        simpa [overlap] using this
      have hch : ∀ w, Ent p2 acc w → acc.par w = some u → (visit c n v acc).s.post w < (visit c n v acc).s.pre v := by
        intro w hw hpw
        obtain ⟨hlw, hp0w, hcl⟩ := hthr w hw hpw
        have fr := frame_visited rel w hw.1
        rw [fr.2, out.2.2.1]
        rcases hcl with hl | hl
        · have rg := hI.ph.1.1.1.range _ hl
          simp only [stamp, ite_true] at rg
          exact rg.2
        · exfalso
          have hne : w ≠ v := fun e => hnv (e ▸ hw.1)
          have hab := O.ab v
          have hsib := O.sib w v u hp0w (hv0 rfl) hne
          omega
      have hpre : ∀ w ∈ acc.s.vis, (visit c n v acc).s.pre w < (visit c n v acc).s.pre v := by
        intro w mw
        rw [(frame_visited rel w mw).1, out.2.2.1]
        exact hI.ph.2.2.2.1 w mw
      have hcu : (visit c n v acc).par v = some u := by rw [out.2.1]; exact hpv
      have hfn := fn_step (c0 := c.c0) hI.fn hI.hu (fun x m => hI.rel.2.1 x m) rfl rfl rfl rfl
        (fun _ _ => rfl) rel (visit_pfix c n v acc hnv) out.1 hcu hch hpre
      have qlog : ∀ w, w ∈ acc.s.vis → ((w, true) ∈ (visit c n v acc).s.log ↔ (w, true) ∈ acc.s.log) :=
        fun w mw => rel_log_iff rel (w, true) mw
      have hcall : childStep c (visit c n) false u v acc = visit c n v acc :=
        childStep_tree_call c _ u v acc hcn
      rw [hcall]
      refine ⟨a v, Or.inr ⟨hnv, rfl⟩, ?_, ?_, fun z m => rel.2.1 z m⟩
      · refine ⟨hfn, rel_trans _ _ _ _ hI.rel rel, ph2_rel c a b par0 y hI.ph rel hD, hGv,
          visit_pi3 c par0 n v acc hI.pi3, pfix_trans hI.pfix (visit_pfix c n v acc hnv), hI.hu,
          fun h => absurd h (by simp), fun _ => ⟨?_, ?_⟩⟩
        · intro k hk hknv
          rw [s3]
          exact hpar2 k hk (fun m => hknv (rel.2.1 k m))
        · intro w hw hpw
          by_cases hwa : w ∈ acc.s.vis
          · have hwe : Ent p2 acc w := ⟨hwa, hw.2⟩
            have hqp : (visit c n v acc).par w = acc.par w := by rw [s3]
            rw [hqp] at hpw
            obtain ⟨hlw, hp0w, hcl⟩ := hthr w hwe hpw
            refine ⟨Nat.le_trans hlw (Nat.le_trans (Nat.le_of_lt_succ (Nat.lt_succ_of_le (by
              have := hlov; omega))) (Nat.le_refl _)), hp0w, ?_⟩
            rcases hcl with hl | hl
            · exact Or.inl ((qlog w hwa).mpr hl)
            · exact Or.inr (by rw [s1]; exact hl)
          · have hwn : Ent acc (visit c n v acc) w := ⟨hw.1, hwa⟩
            rcases out.1.par_in w hwn with e | ⟨w', e, hw'⟩
            · subst e
              exact ⟨Nat.le_refl _, hv0 rfl, out.2.2.2.1⟩
            · exfalso
              rw [e] at hpw
              cases hpw
              exact hw'.2 uacc
      · have := cnt_mono c acc (visit c n v acc) (fun z m => rel.2.1 z m)
        omega
    · have hskip := childStep_tree_skip c (visit c n) u v acc hcn
      rw [hskip]
      exact ⟨lo, Or.inl rfl, hI, hc, fun _ m => m⟩
  | true =>
    by_cases hcn : (overlap c acc.s v && !subsetCi c acc.s v && decide (v ∉ acc.s.vis)) = true
    · have hnv : v ∉ acc.s.vis := by simpa using (Bool.and_eq_true_iff.mp hcn).2
      have hov : overlap c acc.s v = true :=
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hcn).1).1
      have rq := pull_rel c acc u v hI.ph.1.1
      have Dq := d2_pull c acc u v (max acc.s.chi (acc.s.post v)) hI.ph.2.2.2 hnv
      have Pq : Ph2 c a b par0 y (pull acc u v) := ph2_rel c a b par0 y hI.ph rq Dq
      have hpar : ∀ w, (pull acc u v).par v = some w → w ∈ (pull acc u v).s.vis := by
        intro w hw
        simp only [pull, setPar, ite_true, Option.some.injEq] at hw
        rw [← hw]; exact uacc
      have hX : GsVisX (pull acc u v) v := by
        intro g' m hne
        simp only [pull] at m
        rcases List.mem_cons.mp m with e | m
        · exact absurd e hne
        · exact hI.gv g' m
      have hovq : overlap c (pull acc u v).s v = true :=
        overlap_pull c acc v _ hov (Nat.le_max_left _ _)
      have hcq : cnt c (pull acc u v) ≤ n := hc
      have hCall : CallOk c (pull acc u v) v := ⟨hnv, hovq, hpar, hX⟩
      have P3 := pi3_pull c par0 acc u v hI.pi3
      obtain ⟨hD, hGv⟩ := visit_psi c a b par0 x y r C ancx n v (pull acc u v) Pq hCall hcq
      have out := ihN v (pull acc u v) Pq hCall P3 hcq
      have rv := visit_rel c n v (pull acc u v) (pull_good c acc u v hI.ph.1.1) hnv
      have rall := rel_trans _ _ _ _ rq rv
      have hch : ∀ w, Ent p2 acc w → acc.par w = some u →
          (visit c n v (pull acc u v)).s.post w < (visit c n v (pull acc u v)).s.pre v := by
        intro w hw hpw
        have hl := hI.stamped rfl w hw hpw
        have fr := frame_visited rall w hw.1
        rw [fr.2, out.2.2.1]
        have rg := hI.ph.1.1.1.range _ hl
        simp only [stamp, ite_true] at rg
        exact rg.2
      have hpre : ∀ w ∈ acc.s.vis, (visit c n v (pull acc u v)).s.pre w <
          (visit c n v (pull acc u v)).s.pre v := by
        intro w mw
        rw [(frame_visited rall w mw).1, out.2.2.1]
        exact hI.ph.2.2.2.1 w mw
      have hcu : (visit c n v (pull acc u v)).par v = some u := by
        rw [out.2.1]; simp [pull, setPar]
      have hfn := fn_step (c0 := c.c0) (acc' := pull acc u v) hI.fn hI.hu
        (fun x m => hI.rel.2.1 x m) rfl rfl rfl rfl
        (fun x mx => by
          have hx : x ≠ v := fun e => hnv (e ▸ mx)
          simp [pull, setPar, hx]) rv (visit_pfix c n v (pull acc u v) hnv) out.1 hcu hch hpre
      have hqpar : ∀ w, Ent p2 acc w → (visit c n v (pull acc u v)).par w = acc.par w := by
        intro w hw
        have hx : w ≠ v := fun e => hnv (e ▸ hw.1)
        have holdpar : ∀ w', acc.par w = some w' → w' ∈ acc.s.vis := by
          intro w' hw'
          rcases hI.fn.par_in w hw with e | ⟨w2, e, hw2⟩
          · rw [e] at hw'; cases hw'; exact uacc
          · rw [e] at hw'; cases hw'; exact hw2.1
        have := (visit_pfix c n v (pull acc u v) hnv).2 w hw.1 (fun w' hw' => by
          have : (pull acc u v).par w = acc.par w := by simp [pull, setPar, hx]
          rw [this] at hw'; exact holdpar w' hw')
        rw [this]; simp [pull, setPar, hx]
      have hcall : childStep c (visit c n) true u v acc = visit c n v (pull acc u v) :=
        childStep_pull c _ u v acc hcn
      rw [hcall]
      refine ⟨lo, Or.inl rfl, ?_, ?_, fun z m => rall.2.1 z m⟩
      · refine ⟨hfn, rel_trans _ _ _ _ hI.rel rall, ph2_rel c a b par0 y hI.ph rall hD, hGv,
          visit_pi3 c par0 n v (pull acc u v) P3,
          pfix_trans hI.pfix (pfix_trans (pfix_pull acc u v _ hnv) (visit_pfix c n v _ hnv)),
          hI.hu, ?_, fun h => absurd h (by simp)⟩
        intro _ w hw hpw
        by_cases hwa : w ∈ acc.s.vis
        · have hwe : Ent p2 acc w := ⟨hwa, hw.2⟩
          rw [hqpar w hwe] at hpw
          exact (rel_log_iff rall (w, true) hwa).mpr (hI.stamped rfl w hwe hpw)
        · have hwn : Ent (pull acc u v) (visit c n v (pull acc u v)) w := ⟨hw.1, hwa⟩
          rcases out.1.par_in w hwn with e | ⟨w', e, hw'⟩
          · subst e
            refine out.2.2.2.2 ?_
            show b w ≤ max acc.s.chi (acc.s.post w)
            rw [(hI.ph.2.1 w hnv).2]
            exact Nat.le_max_right _ _
          · exfalso
            rw [e] at hpw
            cases hpw
            exact hw'.2 uacc
      · have := cnt_mono c acc _ (fun z m => rall.2.1 z m)
        omega
    · have hskip := childStep_skip c (visit c n) u v acc hcn
      rw [hskip]
      exact ⟨lo, Or.inl rfl, hI, hc, fun _ m => m⟩


theorem fold_nest (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ihN : ∀ (v : W) (q : PState W), Ph2 c a b par0 y q → CallOk c q v → PI3 c.root par0 q →
      cnt c q ≤ n → CallOut b q v (visit c n v q))
    (g : Bool) (u : W) (p2 : PState W) (spre : W → Nat) (kids : List W)
    (hk1 : g = false → ∀ k ∈ kids, p2.par k = some u)
    (hk0 : g = false → ∀ k ∈ kids, par0 k = some u)
    (hsort : g = false → kids.Pairwise (fun s t => spre s ≤ spre t)) :
    ∀ (lo : Nat) (acc : PState W), NFI c a b par0 y g u p2 acc lo →
      (g = false → ∀ k ∈ kids, k ∉ acc.s.vis → lo ≤ a k) →
      (g = false → ∀ w ∈ kids, w ∉ acc.s.vis → spre w = a w) → cnt c acc ≤ n →
      ∃ lo', NFI c a b par0 y g u p2 (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) lo' ∧
        cnt c (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) ≤ n := by
  induction kids with
  | nil => intro lo acc hI _ _ hc; exact ⟨lo, hI, hc⟩
  | cons h rest ihk =>
    intro lo acc hI hlo hsp hc
    simp only [List.foldl_cons]
    obtain ⟨lo', hl', hI', hc', hvm⟩ := step_nest c a b par0 x y r C ancx n ihN g u p2 h
      (fun e => hk1 e h List.mem_cons_self) (fun e => hk0 e h List.mem_cons_self) lo acc
      (fun e hv => hlo e h List.mem_cons_self hv) hI hc
    refine ihk (fun e k m => hk1 e k (List.mem_cons_of_mem _ m))
      (fun e k m => hk0 e k (List.mem_cons_of_mem _ m))
      (fun e => (List.pairwise_cons.mp (hsort e)).2) lo' _ hI' ?_ ?_ hc'
    · intro e k mk nvk
      have nvk' : k ∉ acc.s.vis := fun m => nvk (hvm k m)
      rcases hl' with rfl | ⟨hv, rfl⟩
      · exact hlo e k (List.mem_cons_of_mem _ mk) nvk'
      · have hlt := (List.pairwise_cons.mp (hsort e)).1 k mk
        have h1 := hsp e h List.mem_cons_self hv
        have h2 := hsp e k (List.mem_cons_of_mem _ mk) nvk'
        omega
    · intro e w mw nvw
      exact hsp e w (List.mem_cons_of_mem _ mw) (fun m => nvw (hvm w m))


/-- the exit of a frame: from the fold-level invariant to the call-level one -/
theorem nest_fin (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (y : W) (g : Bool) (lo : Nat)
    (p : PState W) (u : W) (pre_u : Nat) (hnv : u ∉ p.s.vis)
    (hpar : ∀ w, p.par u = some w → w ∈ p.s.vis) (p2 f : PState W)
    (hv2 : p2.s.vis = u :: p.s.vis) (hp2 : p2.par u = p.par u)
    (hpre2 : p2.s.pre u = pre_u) (hpost2 : p2.s.post u = b u) (hchi2 : p2.s.chi = p.s.chi)
    (hlog2 : (u, true) ∉ p2.s.log) (F : NFI c a b par0 y g u p2 f lo) :
    CN p (⟨exitStep u f.s, f.par⟩ : PState W) u ∧ (⟨exitStep u f.s, f.par⟩ : PState W).par u = p.par u ∧
      (⟨exitStep u f.s, f.par⟩ : PState W).s.pre u = pre_u ∧
      ((u, true) ∈ (⟨exitStep u f.s, f.par⟩ : PState W).s.log ∨
        (⟨exitStep u f.s, f.par⟩ : PState W).s.chi < b u) ∧
      (b u ≤ p.s.chi → (u, true) ∈ (⟨exitStep u f.s, f.par⟩ : PState W).s.log) := by
  have hfu : (u, true) ∉ f.s.log := by
    intro m
    by_cases m2 : (u, true) ∈ p2.s.log
    · exact hlog2 m2
    · exact absurd F.hu (F.rel.2.2.2.1 _ m m2)
  have hfpar : f.par u = p.par u := by
    have := F.pfix.2 u F.hu (fun w hw => by
      rw [hp2] at hw; rw [hv2]; exact List.mem_cons_of_mem _ (hpar w hw))
    rw [this, hp2]
  have hpu : ∀ w, f.par u = some w → w ∈ p.s.vis := fun w hw => by
    rw [hfpar] at hw; exact hpar w hw
  have hcn := cn_of_fn F.rel.1 hv2 hnv F.rel.2.1 F.fn hfu hpu
  have hfr := frame_visited F.rel u F.hu
  have hfpost : f.s.post u = b u := by rw [hfr.2, hpost2]
  have hfchi : p.s.chi ≤ f.s.chi := by rw [← hchi2]; exact F.rel.2.2.2.2.1
  refine ⟨hcn, hfpar, ?_, ?_, ?_⟩
  · show (exitStep u f.s).pre u = pre_u
    rw [exitStep_pre, hfr.1, hpre2]
  · show (u, true) ∈ (exitStep u f.s).log ∨ (exitStep u f.s).chi < b u
    by_cases hs : f.s.post u ≤ f.s.chi
    · left
      unfold exitStep; simp [hs]
    · right
      rw [exitStep_chi]; rw [hfpost] at hs; omega
  · intro hb
    show (u, true) ∈ (exitStep u f.s).log
    have hs : f.s.post u ≤ f.s.chi := by rw [hfpost]; omega
    unfold exitStep; simp [hs]

theorem visit_nest (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (u : W) (p : PState W), Ph2 c a b par0 y p → CallOk c p u →
      PI3 c.root par0 p → cnt c p ≤ n → CallOut b p u (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ hCall _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hCall.1⟩
    omega
  | succ n ih =>
    intro u p hP hCall hP3 hc
    have hP' := hP
    obtain ⟨hPI, hSt, hAV, hD⟩ := hP
    obtain ⟨hnv, hov, hpar, hX⟩ := hCall
    have hstamp : c.c0 ≤ a u := called_stamped2 c a b par0 x y r C ancx p hSt hAV u hnv hov
    have hcond : p.s.pre c.t ≤ p.s.pre u := by
      rw [C.t_eq, hPI.2.2.2, (hSt u hnv).1]; exact hstamp
    have D1 := d2_enter c p u hD hnv hcond hpar
    have e1 := enter_rel c p u hPI.1 hnv
    have P1 : Ph2 c a b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ph2_rel c a b par0 y ⟨hPI, hSt, hAV, hD⟩ e1 D1
    have G1 : GsVis (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g' m
      have m' : g' ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
      by_cases e : g' = u
      · rw [e]; exact enterStep_visited c.t u p.s
      · exact enterStep_vis c.t u p.s g' (hX g' m' e)
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
      cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
    have hc1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) ≤ n := by omega
    have hu1 : u ∈ (enterStep c.t u p.s).vis := enterStep_visited c.t u p.s
    have hvis1 : (enterStep c.t u p.s).vis = u :: p.s.vis := by
      unfold enterStep; split <;> rfl
    have hP31 : PI3 c.root par0 (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro v w m nv
      have := hP3 v w m (fun mem => nv (enterStep_vis c.t u p.s v mem))
      rw [show (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.gs = p.s.gs from enterStep_gs c.t u p.s]
      exact this
    have hpu0 : p.par u ≠ some u := fun e => hnv (hpar u e)
    have fin : ∀ (lo : Nat) (p2 f : PState W), p2.s.vis = u :: p.s.vis → p2.par u = p.par u →
        p2.s.pre u = p.s.ts → p2.s.post u = b u → p2.s.chi = p.s.chi →
        (u, true) ∉ p2.s.log → NFI c a b par0 y (decide (u ∈ (enterStep c.t u p.s).gs)) u p2 f lo →
        CallOut b p u (⟨exitStep u f.s, f.par⟩ : PState W) :=
      fun lo p2 f hv2 hp2 hpre2 hpost2 hchi2 hlog2 F =>
        nest_fin c a b par0 y _ lo p u p.s.ts hnv hpar p2 f hv2 hp2 hpre2 hpost2 hchi2 hlog2 F
    have hpre1 : (enterStep c.t u p.s).pre u = p.s.ts := by
      simp [enterStep, hcond, upd_same]
    have hpost1 : (enterStep c.t u p.s).post u = b u := by
      rw [enterStep_post]; exact (hSt u hnv).2
    have hlog1 : (u, true) ∉ (enterStep c.t u p.s).log := by
      intro m
      rcases enterStep_log c.t u p.s _ m with m3 | m3
      · exact hnv (hPI.1.2 u m3)
      · simp at m3
    have hchi1 : (enterStep c.t u p.s).chi = p.s.chi := enterStep_chi c.t u p.s
    simp only [visit]
    split
    · rename_i hg
      have D2' := d2_clear c (enterStep c.t u p.s) p.par u D1
      have P2 : Ph2 c a b par0 y
          (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) :=
        ⟨P1.1, P1.2.1, P1.2.2.1, D2'⟩
      have hP32 : PI3 c.root par0 (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        intro v w m nv
        replace m : clearKids c.root p.par u v = some w := m
        unfold clearKids at m
        by_cases e : p.par v = some u
        · simp only [e, ite_true, Option.some.injEq] at m
          exact Or.inl m.symm
        · simp only [e, ite_false] at m
          exact hP31 v w m nv
      have hp2par : clearKids c.root p.par u u = p.par u := by
        unfold clearKids; rw [if_neg hpu0]
      have I0 : NFI c a b par0 y (decide (u ∈ (enterStep c.t u p.s).gs)) u
          (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W)
          (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) 0 :=
        ⟨fn_refl _ _, rel_refl _ _ e1.1, P2, G1, hP32, pfix_refl _, hu1,
          fun _ v hv => absurd hv.1 hv.2, fun h => absurd (hg.symm.trans h) (by simp)⟩
      obtain ⟨lo', F, _⟩ := fold_nest c a b par0 x y r C ancx n
        (fun v q h1 h2 h3 h4 => ih v q h1 h2 h3 h4)
        (decide (u ∈ (enterStep c.t u p.s).gs)) u
        (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) (enterStep c.t u p.s).pre
        (c.gsucc u) (fun h => absurd (hg.symm.trans h) (by simp))
        (fun h => absurd (hg.symm.trans h) (by simp))
        (fun h => absurd (hg.symm.trans h) (by simp)) 0 _ I0
        (fun h => absurd (hg.symm.trans h) (by simp))
        (fun h => absurd (hg.symm.trans h) (by simp)) hc1
      exact fin lo' _ _ hvis1 hp2par hpre1 hpost1 hchi1 hlog1 F
    · rename_i hg
      have hg' : decide (u ∈ (enterStep c.t u p.s).gs) = false := by simpa using hg
      have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, p.par k = some u :=
        fun k m => mem_kidsOf_par _ _ _ _ _ m
      have kidsNv : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u,
          k ∉ (⟨enterStep c.t u p.s, p.par⟩ : PState W).s.vis := by
        intro k mk hk
        have hkp := kidsPar k mk
        have hk' : k ∈ u :: p.s.vis := by rw [← hvis1]; exact hk
        rcases List.mem_cons.mp hk' with e | e
        · subst e; exact hpu0 hkp
        · exact hnv ((hD.2.1 k e u hkp).1)
      have kids0 : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
        intro k mk
        rcases hP31 k u (kidsPar k mk) (kidsNv k mk) with e | e | e
        · exact absurd (e ▸ hD.2.2.1) hnv
        · exact e
        · exact absurd (G1 k e) (kidsNv k mk)
      have I0 : NFI c a b par0 y (decide (u ∈ (enterStep c.t u p.s).gs)) u
          (⟨enterStep c.t u p.s, p.par⟩ : PState W)
          (⟨enterStep c.t u p.s, p.par⟩ : PState W) 0 :=
        ⟨fn_refl _ _, rel_refl _ _ e1.1, P1, G1, hP31, pfix_refl _, hu1,
          fun h => absurd (hg'.symm.trans h) (by simp),
          fun _ => ⟨fun k hk _ => hk, fun v hv => absurd hv.1 hv.2⟩⟩
      obtain ⟨lo', F, _⟩ := fold_nest c a b par0 x y r C ancx n
        (fun v q h1 h2 h3 h4 => ih v q h1 h2 h3 h4)
        (decide (u ∈ (enterStep c.t u p.s).gs)) u
        (⟨enterStep c.t u p.s, p.par⟩ : PState W) (enterStep c.t u p.s).pre
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)
        (fun _ => kidsPar) (fun _ => kids0) (fun _ => kidsOf_sorted _ _ _ _) 0 _ I0
        (fun _ k _ _ => Nat.zero_le _)
        (fun _ w _ nv => (P1.2.1 w nv).1) hc1
      exact fin lo' (⟨enterStep c.t u p.s, p.par⟩ : PState W) _ hvis1 rfl hpre1 hpost1 hchi1 hlog1 F

end LNF.Reducible.DfsIns
