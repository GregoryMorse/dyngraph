module

public import LNF.Reducible.DfsInsertionPsi

public section

/-! Nesting invariants for the post side: stamped children close before their parent (PS2) and
    stamped siblings are ordered (SIBI), together with the call-structure facts (`Nested`, `VK`)
    needed to maintain them. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-! ## parents of unvisited vertices are kept -/

@[expose] def PKeep (p q : PState W) : Prop :=
  (∀ g ∈ p.s.gs, g ∈ q.s.gs) ∧ (∀ x ∈ p.s.vis, x ∈ q.s.vis) ∧
    ∀ x, x ∉ q.s.vis → x ∉ q.s.gs → ∀ w, w ∈ p.s.vis → p.par x = some w → q.par x = some w

theorem pkeep_refl (p : PState W) : PKeep p p :=
  ⟨fun _ m => m, fun _ m => m, fun _ _ _ _ _ h => h⟩

theorem pkeep_trans {p q r : PState W} (h1 : PKeep p q) (h2 : PKeep q r) : PKeep p r := by
  refine ⟨fun g m => h2.1 g (h1.1 g m), fun x m => h2.2.1 x (h1.2.1 x m), ?_⟩
  intro x nv ng w hw hp
  exact h2.2.2 x nv ng w (h1.2.1 w hw) (h1.2.2 x (fun m => nv (h2.2.1 x m))
    (fun m => ng (h2.1 x m)) w hw hp)

theorem pkeep_pull (p : PState W) (u v : W) (mx : Nat) :
    PKeep p ⟨{ p.s with chi := mx, gs := v :: p.s.gs }, setPar p.par v u⟩ := by
  refine ⟨fun g m => List.mem_cons_of_mem _ m, fun _ m => m, ?_⟩
  intro x nv ng w hw hp
  have hx : x ≠ v := fun e => ng (by rw [e]; exact List.mem_cons_self)
  show setPar p.par v u x = some w
  simp [setPar, hx, hp]

theorem childStep_pkeep (c : Cfg W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, v ∉ q.s.vis → PKeep q (rec v q)) (g : Bool) (u v : W) (q : PState W) :
    PKeep q (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i hc
      exact hrec v q (by simpa using (Bool.and_eq_true_iff.mp hc).2)
    · exact pkeep_refl _
  · simp only [ite_true]
    split
    · rename_i hc
      exact pkeep_trans (pkeep_pull q u v _)
        (hrec v _ (by simpa using (Bool.and_eq_true_iff.mp hc).2))
    · exact pkeep_refl _

theorem fold_pkeep (c : Cfg W) (f : W → PState W → PState W)
    (hf : ∀ v q, v ∉ q.s.vis → PKeep q (f v q)) (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, PKeep acc (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc; exact pkeep_refl _
  | cons v rest ih =>
    intro acc
    simp only [List.foldl_cons]
    exact pkeep_trans (childStep_pkeep c f hf g u v acc) (ih _)

theorem visit_pkeep (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W), u ∉ p.s.vis →
    PKeep p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p _; exact pkeep_refl _
  | succ n ih =>
    intro u p hu
    simp only [visit]
    have h1 : PKeep p (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨fun g m => by
          show g ∈ (enterStep c.t u p.s).gs
          rw [enterStep_gs]; exact m,
        fun x m => enterStep_vis c.t u p.s x m,
        fun x _ _ w _ hp => hp⟩
    have pexit : ∀ q : PState W, PKeep q (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q
      refine ⟨fun g m => ?_, fun x m => ?_, fun x _ _ w _ hp => hp⟩
      · show g ∈ (exitStep u q.s).gs
        rw [exitStep_gs]; exact m
      · show x ∈ (exitStep u q.s).vis
        rw [exitStep_vis]; exact m
    split
    · have h2 : PKeep p (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        refine ⟨h1.1, h1.2.1, fun x nv ng w hw hp => ?_⟩
        show clearKids c.root p.par u x = some w
        unfold clearKids
        have : p.par x ≠ some u := by
          rw [hp]; intro e
          have := Option.some.inj e
          exact hu (by rw [← this]; exact hw)
        rw [if_neg this]; exact hp
      exact pkeep_trans h2 (pkeep_trans
        (fold_pkeep c (visit c n) (fun v q hv => ih v q hv) _ u (c.gsucc u) _) (pexit _))
    · exact pkeep_trans h1 (pkeep_trans
        (fold_pkeep c (visit c n) (fun v q hv => ih v q hv) _ u
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _) (pexit _))


/-! ## parents of visited vertices are frozen -/

/-- visited vertices whose parent was already visited keep that parent -/
@[expose] def PFix (p q : PState W) : Prop :=
  (∀ x ∈ p.s.vis, x ∈ q.s.vis) ∧
    ∀ x ∈ p.s.vis, (∀ w, p.par x = some w → w ∈ p.s.vis) → q.par x = p.par x

theorem pfix_refl (p : PState W) : PFix p p := ⟨fun _ m => m, fun _ _ _ => rfl⟩

theorem pfix_trans {p q r : PState W} (h1 : PFix p q) (h2 : PFix q r) : PFix p r := by
  refine ⟨fun x m => h2.1 x (h1.1 x m), fun x m hw => ?_⟩
  have e1 := h1.2 x m hw
  have e2 := h2.2 x (h1.1 x m) (fun w hq => h1.1 w (hw w (by rw [← e1]; exact hq)))
  exact e2.trans e1

theorem pfix_pull (p : PState W) (u v : W) (mx : Nat) (hv : v ∉ p.s.vis) :
    PFix p ⟨{ p.s with chi := mx, gs := v :: p.s.gs }, setPar p.par v u⟩ := by
  refine ⟨fun _ m => m, fun x m _ => ?_⟩
  have hx : x ≠ v := fun e => hv (by rw [← e]; exact m)
  show setPar p.par v u x = p.par x
  simp [setPar, hx]

theorem childStep_pfix (c : Cfg W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, v ∉ q.s.vis → PFix q (rec v q)) (g : Bool) (u v : W) (q : PState W) :
    PFix q (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i hc
      exact hrec v q (by simpa using (Bool.and_eq_true_iff.mp hc).2)
    · exact pfix_refl _
  · simp only [ite_true]
    split
    · rename_i hc
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      exact pfix_trans (pfix_pull q u v _ hv) (hrec v _ hv)
    · exact pfix_refl _

theorem fold_pfix (c : Cfg W) (f : W → PState W → PState W)
    (hf : ∀ v q, v ∉ q.s.vis → PFix q (f v q)) (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, PFix acc (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc; exact pfix_refl _
  | cons v rest ih =>
    intro acc
    simp only [List.foldl_cons]
    exact pfix_trans (childStep_pfix c f hf g u v acc) (ih _)

theorem visit_pfix (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W), u ∉ p.s.vis →
    PFix p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p _; exact pfix_refl _
  | succ n ih =>
    intro u p hu
    simp only [visit]
    have h1 : PFix p (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨fun x m => enterStep_vis c.t u p.s x m, fun x _ _ => rfl⟩
    have pexit : ∀ q : PState W, PFix q (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q
      refine ⟨fun x m => ?_, fun x _ _ => rfl⟩
      show x ∈ (exitStep u q.s).vis
      rw [exitStep_vis]; exact m
    split
    · have h2 : PFix p (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        refine ⟨h1.1, fun x m hw => ?_⟩
        show clearKids c.root p.par u x = p.par x
        unfold clearKids
        have : p.par x ≠ some u := by
          intro e; exact hu (hw u e)
        rw [if_neg this]
      exact pfix_trans h2 (pfix_trans
        (fold_pfix c (visit c n) (fun v q hv => ih v q hv) _ u (c.gsucc u) _) (pexit _))
    · exact pfix_trans h1 (pfix_trans
        (fold_pfix c (visit c n) (fun v q hv => ih v q hv) _ u
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _) (pexit _))

/-- arrays of visited vertices never change again -/
theorem frame_visited {c0 : Nat} {p q : PState W} (h : Rel c0 p q) (x : W) (hx : x ∈ p.s.vis) :
    q.s.pre x = p.s.pre x ∧ q.s.post x = p.s.post x := by
  refine ⟨h.2.2.2.2.2.1 x (fun m => ?_), h.2.2.2.2.2.2 x (fun m => ?_)⟩
  · by_cases m' : (x, false) ∈ p.s.log
    · exact m'
    · exact absurd hx (h.2.2.2.1 _ m m')
  · by_cases m' : (x, true) ∈ p.s.log
    · exact m'
    · exact absurd hx (h.2.2.2.1 _ m m')


/-! ## nesting invariants over the vertices entered between two states -/

@[expose] def Ent (p q : PState W) (z : W) : Prop := z ∈ q.s.vis ∧ z ∉ p.s.vis

/-- parent-before-exit and sibling order among the entered vertices -/
structure Nst (p q : PState W) : Prop where
  ps2 : ∀ v w, Ent p q v → Ent p q w → q.par v = some w → (v, true) ∈ q.s.log →
    (w, true) ∈ q.s.log → q.s.post v < q.s.post w
  sib : ∀ v w s, Ent p q v → Ent p q w → v ≠ w → q.par v = some s → q.par w = some s →
    q.s.pre v < q.s.pre w → q.s.post v < q.s.pre w

/-- fold level: entered vertices hang below the frame `u` or below other entered vertices -/
structure FN (p2 acc : PState W) (u : W) : Prop where
  par_in : ∀ z, Ent p2 acc z → acc.par z = some u ∨ ∃ w, acc.par z = some w ∧ Ent p2 acc w
  nst : Nst p2 acc

/-- call level: the entered vertices form the subtree of `c` -/
structure CN (p q : PState W) (c : W) : Prop where
  ent_c : Ent p q c
  par_in : ∀ z, Ent p q z → z = c ∨ ∃ w, q.par z = some w ∧ Ent p q w
  nst : Nst p q

/-- adding one completed child call to a fold -/
theorem fn_step {c0 : Nat} {p2 acc acc' q : PState W} {u c : W}
    (hF : FN p2 acc u) (hu : u ∈ p2.s.vis) (hmono : ∀ x ∈ p2.s.vis, x ∈ acc.s.vis)
    (hv : acc'.s.vis = acc.s.vis) (hl : acc'.s.log = acc.s.log)
    (hpre1 : acc'.s.pre = acc.s.pre) (hpost1 : acc'.s.post = acc.s.post)
    (hpar : ∀ x ∈ acc.s.vis, acc'.par x = acc.par x)
    (hRel : Rel c0 acc' q) (hPF : PFix acc' q) (hC : CN acc' q c)
    (hcu : q.par c = some u)
    (hchild : ∀ v, Ent p2 acc v → acc.par v = some u → q.s.post v < q.s.pre c)
    (hpre : ∀ v ∈ acc.s.vis, q.s.pre v < q.s.pre c) : FN p2 q u := by
  have hu' : u ∈ acc.s.vis := hmono u hu
  -- old parents are visited
  have oldpar : ∀ z, Ent p2 acc z → ∀ w, acc.par z = some w → w ∈ acc.s.vis := by
    intro z hz w hw
    rcases hF.par_in z hz with e | ⟨w', e, hw'⟩
    · rw [e] at hw; cases hw; exact hu'
    · rw [e] at hw; cases hw; exact hw'.1
  have qpar : ∀ z, Ent p2 acc z → q.par z = acc.par z := by
    intro z hz
    have := hPF.2 z (by rw [hv]; exact hz.1) (fun w hw => by
      rw [hv]; rw [hpar z hz.1] at hw; exact oldpar z hz w hw)
    rw [this]; exact hpar z hz.1
  have qlog : ∀ z, z ∈ acc.s.vis → ∀ b, (z, b) ∈ q.s.log ↔ (z, b) ∈ acc.s.log := by
    intro z hz b
    rw [rel_log_iff hRel (z, b) (by rw [hv]; exact hz), hl]
  have qarr : ∀ z, z ∈ acc.s.vis → q.s.pre z = acc.s.pre z ∧ q.s.post z = acc.s.post z := by
    intro z hz
    have := frame_visited hRel z (by rw [hv]; exact hz)
    have h1 : acc'.s.pre z = acc.s.pre z := by rw [hpre1]
    have h2 : acc'.s.post z = acc.s.post z := by rw [hpost1]
    exact ⟨this.1.trans h1, this.2.trans h2⟩
  have disj : ∀ z, Ent acc' q z → z ∉ acc.s.vis := fun z hz => by rw [← hv]; exact hz.2
  have split : ∀ z, Ent p2 q z → Ent p2 acc z ∨ Ent acc' q z := by
    intro z hz
    by_cases m : z ∈ acc.s.vis
    · exact Or.inl ⟨m, hz.2⟩
    · exact Or.inr ⟨hz.1, by rw [hv]; exact m⟩
  have up1 : ∀ z, Ent p2 acc z → Ent p2 q z := fun z hz => ⟨hRel.2.1 z (by rw [hv]; exact hz.1), hz.2⟩
  have up2 : ∀ z, Ent acc' q z → Ent p2 q z := fun z hz =>
    ⟨hz.1, fun m => hz.2 (by rw [hv]; exact hmono z m)⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    rcases split z hz with h | h
    · rcases hF.par_in z h with e | ⟨w, e, hw⟩
      · exact Or.inl (by rw [qpar z h]; exact e)
      · exact Or.inr ⟨w, by rw [qpar z h]; exact e, up1 w hw⟩
    · rcases hC.par_in z h with e | ⟨w, e, hw⟩
      · subst e; exact Or.inl hcu
      · exact Or.inr ⟨w, e, up2 w hw⟩
  · intro v w hv' hw' hp hlv hlw
    rcases split v hv' with h1 | h1 <;> rcases split w hw' with h2 | h2
    · rw [qpar v h1] at hp
      rw [(qlog v h1.1 true)] at hlv
      rw [(qlog w h2.1 true)] at hlw
      rw [(qarr v h1.1).2, (qarr w h2.1).2]
      exact hF.nst.ps2 v w h1 h2 hp hlv hlw
    · exfalso
      rw [qpar v h1] at hp
      rcases hF.par_in v h1 with e | ⟨w', e, hw''⟩
      · rw [e] at hp; cases hp; exact hw'.2 hu
      · rw [e] at hp; cases hp; exact disj w h2 hw''.1
    · exfalso
      rcases hC.par_in v h1 with e | ⟨w', e, hw''⟩
      · subst e; rw [hcu] at hp; cases hp; exact hw'.2 hu
      · rw [e] at hp; cases hp; exact disj _ hw'' h2.1
    · exact hC.nst.ps2 v w h1 h2 hp hlv hlw
  · intro v w s hv' hw' hne hpv hpw hlt
    rcases split v hv' with h1 | h1 <;> rcases split w hw' with h2 | h2
    · rw [qpar v h1] at hpv
      rw [qpar w h2] at hpw
      rw [(qarr v h1.1).2]
      rw [(qarr v h1.1).1, (qarr w h2.1).1] at hlt
      rw [(qarr w h2.1).1]
      exact hF.nst.sib v w s h1 h2 hne hpv hpw hlt
    · -- w is the new top child, s = u
      rcases hC.par_in w h2 with e | ⟨w', e, hw''⟩
      · subst e
        rw [hcu] at hpw; cases hpw
        rw [qpar v h1] at hpv
        exact hchild v h1 hpv
      · exfalso
        rw [e] at hpw; cases hpw
        rw [qpar v h1] at hpv
        rcases hF.par_in v h1 with e2 | ⟨w2, e2, hw2⟩
        · rw [e2] at hpv; cases hpv; exact hw''.2 (by rw [hv]; exact hmono _ hu)
        · rw [e2] at hpv; cases hpv; exact disj _ hw'' hw2.1
    · exfalso
      rcases hC.par_in v h1 with e | ⟨w', e, hw''⟩
      · subst e
        rw [hcu] at hpv; cases hpv
        rw [qpar w h2] at hpw
        rcases hF.par_in w h2 with e2 | ⟨w2, e2, hw2⟩
        · have := hpre w h2.1
          have := (qarr w h2.1).1
          omega
        · rw [e2] at hpw; cases hpw; exact hw2.2 hu
      · rw [e] at hpv; cases hpv
        rw [qpar w h2] at hpw
        rcases hF.par_in w h2 with e2 | ⟨w2, e2, hw2⟩
        · rw [e2] at hpw; cases hpw; exact hw''.2 (by rw [hv]; exact hmono _ hu)
        · rw [e2] at hpw; cases hpw; exact disj _ hw'' hw2.1
    · exact hC.nst.sib v w s h1 h2 hne hpv hpw hlt


theorem exit_post_self (u : W) (s : IState W) (hn : (u, true) ∉ s.log)
    (h : (u, true) ∈ (exitStep u s).log) : (exitStep u s).post u = s.ts := by
  unfold exitStep at h ⊢
  by_cases g : s.post u ≤ s.chi
  · simp only [g, ite_true]; exact upd_same _ _ _
  · simp only [g, ite_false] at h; exact absurd h hn

theorem exit_post_other (u z : W) (hz : z ≠ u) (s : IState W) :
    (exitStep u s).post z = s.post z := by
  unfold exitStep
  split
  · exact upd_other _ _ _ _ hz
  · rfl

/-- a finished call: the fold-level invariant yields the call-level one -/
theorem cn_of_fn {c0 : Nat} {p p2 f : PState W} {u : W} (hG : Good c0 f)
    (hp2 : p2.s.vis = u :: p.s.vis) (hu : u ∉ p.s.vis) (hmono : ∀ x ∈ p2.s.vis, x ∈ f.s.vis)
    (hF : FN p2 f u) (hfu : (u, true) ∉ f.s.log) (hpu : ∀ w, f.par u = some w → w ∈ p.s.vis) :
    CN p (⟨exitStep u f.s, f.par⟩ : PState W) u := by
  have hvis : (⟨exitStep u f.s, f.par⟩ : PState W).s.vis = f.s.vis := exitStep_vis u f.s
  have hu2 : u ∈ f.s.vis := hmono u (by rw [hp2]; exact List.mem_cons_self)
  have entiff : ∀ z, Ent p (⟨exitStep u f.s, f.par⟩ : PState W) z ↔ z = u ∨ Ent p2 f z := by
    intro z
    constructor
    · intro hz
      by_cases e : z = u
      · exact Or.inl e
      · right
        refine ⟨by rw [← hvis]; exact hz.1, ?_⟩
        rw [hp2]
        intro m
        rcases List.mem_cons.mp m with m | m
        · exact e m
        · exact hz.2 m
    · intro h
      rcases h with e | h
      · subst e; exact ⟨by rw [hvis]; exact hu2, hu⟩
      · refine ⟨by rw [hvis]; exact h.1, fun m => h.2 ?_⟩
        rw [hp2]; exact List.mem_cons_of_mem _ m
  have entf : ∀ z, Ent p2 f z → z ≠ u := fun z hz e => hz.2 (by rw [hp2, e]; exact List.mem_cons_self)
  have post_other : ∀ z, z ≠ u → (⟨exitStep u f.s, f.par⟩ : PState W).s.post z = f.s.post z :=
    fun z hz => exit_post_other u z hz f.s
  have log_other : ∀ z b, z ≠ u → ((z, b) ∈ (exitStep u f.s).log ↔ (z, b) ∈ f.s.log) := by
    intro z b hz
    constructor
    · intro m
      rcases exitStep_log u f.s _ m with m | m
      · exact m
      · exact absurd (Prod.mk.inj m).1 hz
    · exact exitStep_log_sup u f.s _
  have pre_eq : (⟨exitStep u f.s, f.par⟩ : PState W).s.pre = f.s.pre := exitStep_pre u f.s
  refine ⟨(entiff u).mpr (Or.inl rfl), ?_, ⟨?_, ?_⟩⟩
  · intro z hz
    rcases (entiff z).mp hz with e | h
    · exact Or.inl e
    · right
      rcases hF.par_in z h with e | ⟨w, e, hw⟩
      · exact ⟨u, e, (entiff u).mpr (Or.inl rfl)⟩
      · exact ⟨w, e, (entiff w).mpr (Or.inr hw)⟩
  · intro v w hv hw hp hlv hlw
    rcases (entiff v).mp hv with e | h1
    · exfalso
      subst e
      exact hw.2 (hpu w hp)
    · have hvu := entf v h1
      rcases (entiff w).mp hw with e2 | h2
      · subst e2
        have hpu2 := exit_post_self w f.s hfu hlw
        have hv_log : (v, true) ∈ f.s.log := (log_other v true hvu).mp hlv
        have rg := hG.1.range _ hv_log
        simp only [stamp, ite_true] at rg
        show (exitStep w f.s).post v < (exitStep w f.s).post w
        rw [hpu2, exit_post_other w v hvu f.s]
        exact rg.2
      · have hwu := entf w h2
        show (exitStep u f.s).post v < (exitStep u f.s).post w
        rw [exit_post_other u v hvu f.s, exit_post_other u w hwu f.s]
        exact hF.nst.ps2 v w h1 h2 hp ((log_other v true hvu).mp hlv)
          ((log_other w true hwu).mp hlw)
  · intro v w s hv hw hne hpv hpw hlt
    rcases (entiff v).mp hv with e | h1
    · exfalso
      subst e
      have hs := hpu s hpv
      rcases (entiff w).mp hw with e2 | h2
      · exact hne e2.symm
      · rcases hF.par_in w h2 with e3 | ⟨w3, e3, hw3⟩
        · have : s = v := by
            have : f.par w = some s := hpw
            rw [e3] at this; exact (Option.some.inj this).symm
          exact hu (this ▸ hs)
        · have : s = w3 := by
            have : f.par w = some s := hpw
            rw [e3] at this; exact (Option.some.inj this).symm
          exact hw3.2 (this ▸ (by rw [hp2]; exact List.mem_cons_of_mem _ hs))
    · rcases (entiff w).mp hw with e2 | h2
      · exfalso
        subst e2
        have hs := hpu s hpw
        rcases hF.par_in v h1 with e3 | ⟨w3, e3, hw3⟩
        · have : s = w := by
            have : f.par v = some s := hpv
            rw [e3] at this; exact (Option.some.inj this).symm
          exact hu (this ▸ hs)
        · have : s = w3 := by
            have : f.par v = some s := hpv
            rw [e3] at this; exact (Option.some.inj this).symm
          exact hw3.2 (this ▸ (by rw [hp2]; exact List.mem_cons_of_mem _ hs))
      · have hvu := entf v h1
        have hwu := entf w h2
        show (exitStep u f.s).post v < (exitStep u f.s).pre w
        rw [exit_post_other u v hvu f.s, exitStep_pre]
        have hlt' : f.s.pre v < f.s.pre w := by
          have : (exitStep u f.s).pre v < (exitStep u f.s).pre w := hlt
          rwa [exitStep_pre] at this
        exact hF.nst.sib v w s h1 h2 hne hpv hpw hlt'

end LNF.Reducible.DfsIns
