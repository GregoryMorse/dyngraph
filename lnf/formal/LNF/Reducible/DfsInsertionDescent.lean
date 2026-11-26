module

public import LNF.Reducible.DfsInsertionGraph

public section

/-! Tree frames of the insertion model: after `y` has finished (all of `gs` visited) the run
    consists of tree frames only, so `chi`, `gs` and `par` are stable (phase 2). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

theorem mem_kidsOf_par (vs : List W) (pre : W → Nat) (par : W → Option W) (u v : W)
    (m : v ∈ kidsOf vs pre par u) : par v = some u := by
  unfold kidsOf sortPre at m
  have := (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp m)).2
  simpa using this

@[expose] def GsVis (p : PState W) : Prop := ∀ g ∈ p.s.gs, g ∈ p.s.vis

theorem fold_tree_stable (c : Cfg W) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), GsVis q → w ∉ q.s.vis →
      (visit c n w q).s.chi = q.s.chi ∧ (visit c n w q).s.gs = q.s.gs ∧
      (visit c n w q).par = q.par)
    (u : W) (kids : List W) :
    ∀ acc : PState W, GsVis acc →
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.chi = acc.s.chi ∧
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.gs = acc.s.gs ∧
      (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).par = acc.par := by
  induction kids with
  | nil => intro acc _; exact ⟨rfl, rfl, rfl⟩
  | cons v rest ihk =>
    intro acc hacc
    simp only [List.foldl_cons]
    have step : GsVis (childStep c (visit c n) false u v acc) ∧
        (childStep c (visit c n) false u v acc).s.chi = acc.s.chi ∧
        (childStep c (visit c n) false u v acc).s.gs = acc.s.gs ∧
        (childStep c (visit c n) false u v acc).par = acc.par := by
      unfold childStep
      simp only [Bool.false_eq_true, ite_false]
      by_cases h : (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true
      · rw [if_pos h]
        have hv : v ∉ acc.s.vis := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
        obtain ⟨s1, s2, s3⟩ := ih v acc hacc hv
        refine ⟨?_, s1, s2, s3⟩
        intro g m
        rw [s2] at m
        exact visit_vis_mono c n v acc g (hacc g m)
      · rw [if_neg h]; exact ⟨hacc, rfl, rfl, rfl⟩
    obtain ⟨g0, s1, s2, s3⟩ := step
    obtain ⟨t1, t2, t3⟩ := ihk _ g0
    exact ⟨t1.trans s1, t2.trans s2, t3.trans s3⟩

/-- phase 2: when every `gs` vertex is visited, a tree-frame run does not touch `chi`, `gs`,
    `par`. -/
theorem visit_tree_stable (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W),
    GsVis p → u ∉ p.s.vis →
    (visit c n u p).s.chi = p.s.chi ∧ (visit c n u p).s.gs = p.s.gs ∧
      (visit c n u p).par = p.par := by
  intro n
  induction n with
  | zero => intro u p _ _; exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    intro u p hp hu
    have hng : u ∉ p.s.gs := fun m => hu (hp u m)
    have h1 : GsVis (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g m
      have m' : g ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
      exact enterStep_vis c.t u p.s g (hp g m')
    have hf := fold_tree_stable c n ih u (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ h1
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_, ?_⟩
    · show (exitStep u _).chi = _
      rw [exitStep_chi]
      exact hf.1.trans (enterStep_chi c.t u p.s)
    · show (exitStep u _).gs = _
      rw [exitStep_gs]
      exact hf.2.1.trans (enterStep_gs c.t u p.s)
    · exact hf.2.2

/-! ## Old-tree ancestry -/

/-- `u` is an ancestor-or-self of `v` along `par0` -/
inductive Anc0 (par0 : W → Option W) : W → W → Prop
  | refl (a : W) : Anc0 par0 a a
  | step {a m b : W} : Anc0 par0 a m → par0 b = some m → Anc0 par0 a b

theorem anc_head {par0 : W → Option W} {k u z : W} (hk : par0 k = some u)
    (h : Anc0 par0 k z) : Anc0 par0 u z := by
  induction h with
  | refl => exact Anc0.step (Anc0.refl u) hk
  | step _ hb ih => exact Anc0.step ih hb

theorem anc_child {par0 : W → Option W} {u z : W} (h : Anc0 par0 u z) (ne : u ≠ z) :
    ∃ k, par0 k = some u ∧ Anc0 par0 k z := by
  induction h with
  | refl => exact absurd rfl ne
  | @step m b h' hb ih =>
    by_cases e : u = m
    · subst e; exact ⟨b, hb, Anc0.refl b⟩
    · obtain ⟨k, hk, hr⟩ := ih e
      exact ⟨k, hk, Anc0.step hr hb⟩

theorem anc_last {par0 : W → Option W} {x y u : W} (hy : par0 y = some x)
    (h : Anc0 par0 u y) (ne : u ≠ y) : Anc0 par0 u x := by
  cases h with
  | refl => exact absurd rfl ne
  | step h' hb =>
    rw [hy] at hb
    have := Option.some.inj hb
    subst this
    exact h'

theorem step_a {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) (hy : par0 y = some x) {v w : W}
    (h : par0 v = some w) : a w < a v := by
  by_cases e : v = y
  · rw [e] at h
    rw [hy] at h
    have hw : x = w := Option.some.inj h
    rw [e, ← hw]
    have := O.ab x; have := O.fwd; omega
  · exact (O.nest v w h e).1

theorem anc_a {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) (hy : par0 y = some x) {u v : W}
    (h : Anc0 par0 u v) : a u ≤ a v := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hb ih => have := step_a O hy hb; omega

theorem contain {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) {u v : W}
    (h : Anc0 par0 u v) (hn : ¬ Anc0 par0 y v) : a u ≤ a v ∧ b v ≤ b u := by
  induction h with
  | refl => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | @step m bb h' hb ih =>
    have hm : ¬ Anc0 par0 y m := fun hh => hn (Anc0.step hh hb)
    have hby : bb ≠ y := fun e => hn (by rw [e]; exact Anc0.refl y)
    have n1 := O.nest bb m hb hby
    have i1 := ih hm
    exact ⟨by omega, by omega⟩

theorem not_anc_y_x {a b : W → Nat} {par0 : W → Option W} {c0 : Nat} {x y r : W}
    (O : OldFacts a b par0 c0 x y r) (hy : par0 y = some x) : ¬ Anc0 par0 y x := by
  intro h
  have := anc_a O hy h
  have := O.ab x; have := O.fwd
  omega

/-! ## Pristine tree frames (before `y` is entered) -/

/-- no graph frame has run yet: `gs = [y]`, `y` unvisited, original parents, `chi = post y` -/
@[expose] def Pr (b : W → Nat) (par0 : W → Option W) (y : W) (p : PState W) : Prop :=
  p.s.gs = [y] ∧ y ∉ p.s.vis ∧ p.par = par0 ∧ p.s.chi = b y

theorem fold_pristine (c : Cfg W) (b : W → Nat) (par0 : W → Option W) (y : W) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), Pr b par0 y q → ¬ Anc0 par0 w y → w ∉ q.s.vis →
      Pr b par0 y (visit c n w q) ∧ ∀ z ∈ (visit c n w q).s.vis, z ∈ q.s.vis ∨ Anc0 par0 w z)
    (u : W) (hu : ¬ Anc0 par0 u y) (kids : List W) (hk : ∀ k ∈ kids, par0 k = some u) :
    ∀ acc : PState W, Pr b par0 y acc →
      Pr b par0 y (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) ∧
      ∀ z ∈ (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.vis,
        z ∈ acc.s.vis ∨ Anc0 par0 u z := by
  induction kids with
  | nil => intro acc h; exact ⟨h, fun z m => Or.inl m⟩
  | cons v rest ihk =>
    intro acc hacc
    simp only [List.foldl_cons]
    have hv := hk v List.mem_cons_self
    have step : Pr b par0 y (childStep c (visit c n) false u v acc) ∧
        ∀ z ∈ (childStep c (visit c n) false u v acc).s.vis, z ∈ acc.s.vis ∨ Anc0 par0 u z := by
      unfold childStep
      simp only [Bool.false_eq_true, ite_false]
      by_cases h : (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true
      · rw [if_pos h]
        have hvv : v ∉ acc.s.vis := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h.2
        have nv : ¬ Anc0 par0 v y := fun hh => hu (anc_head hv hh)
        obtain ⟨p1, p2⟩ := ih v acc hacc nv hvv
        refine ⟨p1, fun z m => ?_⟩
        rcases p2 z m with e | e
        · exact Or.inl e
        · exact Or.inr (anc_head hv e)
      · rw [if_neg h]; exact ⟨hacc, fun z m => Or.inl m⟩
    obtain ⟨s1, s2⟩ := step
    obtain ⟨t1, t2⟩ := ihk (fun k m => hk k (List.mem_cons_of_mem _ m)) _ s1
    refine ⟨t1, fun z m => ?_⟩
    rcases t2 z m with e | e
    · exact s2 z e
    · exact Or.inr e

theorem visit_pristine (c : Cfg W) (b : W → Nat) (par0 : W → Option W) (y : W) :
    ∀ (n : Nat) (u : W) (p : PState W), Pr b par0 y p → ¬ Anc0 par0 u y → u ∉ p.s.vis →
    Pr b par0 y (visit c n u p) ∧
      ∀ z ∈ (visit c n u p).s.vis, z ∈ p.s.vis ∨ Anc0 par0 u z := by
  intro n
  induction n with
  | zero => intro u p h _ _; exact ⟨h, fun z m => Or.inl m⟩
  | succ n ih =>
    intro u p hp hnA hu
    have huy : u ≠ y := fun e => hnA (e ▸ Anc0.refl u)
    obtain ⟨hgs, hyv, hpar, hchi⟩ := hp
    have hng : u ∉ p.s.gs := by rw [hgs]; simpa using huy
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    have h1 : Pr b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      refine ⟨?_, ?_, hpar, ?_⟩
      · show (enterStep c.t u p.s).gs = [y]; rw [enterStep_gs]; exact hgs
      · intro m
        rcases enterStep_vis_sub c.t u p.s y m with e | e
        · exact huy e.symm
        · exact hyv e
      · show (enterStep c.t u p.s).chi = b y; rw [enterStep_chi]; exact hchi
    have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
      intro k m
      rw [← hpar]
      exact mem_kidsOf_par _ _ _ _ _ m
    have hf := fold_pristine c b par0 y n ih u hnA _ kidsPar _ h1
    simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · show (exitStep u _).gs = [y]; rw [exitStep_gs]; exact hf.1.1
    · show y ∉ (exitStep u _).vis; rw [exitStep_vis]; exact hf.1.2.1
    · exact hf.1.2.2.1
    · show (exitStep u _).chi = b y; rw [exitStep_chi]; exact hf.1.2.2.2
    · intro z m
      have m' : z ∈ (List.foldl (fun q v => childStep c (visit c n) false u v q)
          (⟨enterStep c.t u p.s, p.par⟩ : PState W)
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)).s.vis := by
        have : z ∈ (exitStep u _).vis := m
        rwa [exitStep_vis] at this
      rcases hf.2 z m' with e | e
      · rcases enterStep_vis_sub c.t u p.s z e with e' | e'
        · exact Or.inr (by rw [e']; exact Anc0.refl u)
        · exact Or.inl e'
      · exact Or.inr e

/-! ## Descent to `y` -/

theorem anc_trans {par0 : W → Option W} {p q z : W} (h1 : Anc0 par0 p q) (h2 : Anc0 par0 q z) :
    Anc0 par0 p z := by
  induction h2 with
  | refl => exact h1
  | step _ hb ih => exact Anc0.step ih hb

@[expose] def AncVis (par0 : W → Option W) (u : W) (p : PState W) : Prop :=
  ∀ w, Anc0 par0 w u → w ≠ u → w ∈ p.s.vis

@[expose] def PV (par0 : W → Option W) (y u : W) (p : PState W) : Prop :=
  ∀ z ∈ p.s.vis, Anc0 par0 z y → Anc0 par0 z u

theorem ancvis_child {par0 : W → Option W} {u k : W} {p : PState W} (hk : par0 k = some u)
    (hu : u ∈ p.s.vis) (h : AncVis par0 u p) : AncVis par0 k p := by
  intro w hw hne
  cases hw with
  | refl => exact absurd rfl hne
  | step h' hb =>
    rw [hk] at hb
    have e := Option.some.inj hb
    rw [← e] at h'
    by_cases hwu : w = u
    · rw [hwu]; exact hu
    · exact h w h' hwu

theorem mem_kidsOf_of (vs : List W) (pre : W → Nat) (par : W → Option W) (u v : W)
    (hv : v ∈ vs) (hp : par v = some u) : v ∈ kidsOf vs pre par u := by
  unfold kidsOf sortPre
  exact (List.mergeSort_perm _ _).mem_iff.mpr (List.mem_filter.mpr ⟨hv, by simpa using hp⟩)

theorem env_enter (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (u : W) (p : PState W)
    (E : Env c a b par0 p) (hu : u ∉ p.s.vis) :
    Env c a b par0 ⟨enterStep c.t u p.s, p.par⟩ := by
  have er := enter_rel c p u E.good hu
  refine ⟨⟨er.1.1, er.1.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v nv
    have nv' : v ∉ p.s.vis := fun m => nv (enterStep_vis c.t u p.s v m)
    have fr := frame_unvisited c.c0 p _ er v nv
    exact ⟨fr.1.trans (E.stamps v nv').1, fr.2.trans (E.stamps v nv').2⟩
  · show b c.t ≤ (enterStep c.t u p.s).chi
    rw [enterStep_chi]; exact E.chilo
  · intro v w m nw
    exact E.pi v w m (fun mm => nw (enterStep_vis c.t u p.s w mm))
  · exact fun v w m => E.te v w m
  · intro v w m nw nv ng
    have ng' : v ∉ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact ng
    exact E.pi2 v w m (fun mm => nw (enterStep_vis c.t u p.s w mm))
      (fun mm => nv (enterStep_vis c.t u p.s v mm)) ng'

/-- state after `y` finished: window bound, chain visited, `y` visited, every `gs` vertex
    visited, and `y`'s graph successors covered -/
@[expose] def DnF (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W) (q : PState W) : Prop :=
  q.s.chi < b r ∧ AV c a b x r q ∧ y ∈ q.s.vis ∧ GsVis q ∧ (∀ v ∈ c.gsucc y, Covd c a b r q v) ∧
    (∀ g ∈ q.s.gs, CovAll c a b r q g) ∧ AncVis par0 y q

theorem dnf_tree (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W) (n : Nat) (k : W) (q : PState W)
    (h : DnF c a b par0 x y r q) (hk : k ∉ q.s.vis) : DnF c a b par0 x y r (visit c n k q) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨s1, s2, _⟩ := visit_tree_stable c n k q h4 hk
  have vm := visit_vis_mono c n k q
  refine ⟨by rw [s1]; exact h1, av_mono c a b x r _ _ vm h2, vm y h3, ?_,
    fun v m => covd_mono c a b r _ _ v vm (h5 v m), ?_, fun w hw hne => vm w (h7 w hw hne)⟩
  · intro g m
    rw [s2] at m
    exact vm g (h4 g m)
  · intro g m v mv
    rw [s2] at m
    exact covd_mono c a b r _ _ v vm (h6 g m v mv)

theorem dnf_exit (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r u : W) (q : PState W)
    (h : DnF c a b par0 x y r q) : DnF c a b par0 x y r ⟨exitStep u q.s, q.par⟩ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have ev : (⟨exitStep u q.s, q.par⟩ : PState W).s.vis = q.s.vis := exitStep_vis u q.s
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show (exitStep u q.s).chi < b r; rw [exitStep_chi]; exact h1
  · exact av_mono c a b x r _ _ (fun z m => by rw [ev]; exact m) h2
  · rw [ev]; exact h3
  · intro g m
    have m' : g ∈ q.s.gs := by
      have : g ∈ (exitStep u q.s).gs := m
      rwa [exitStep_gs] at this
    rw [ev]; exact h4 g m'
  · intro v m
    exact covd_mono c a b r _ _ v (fun z mm => by rw [ev]; exact mm) (h5 v m)
  · intro g m v mv
    have m' : g ∈ q.s.gs := by
      have : g ∈ (exitStep u q.s).gs := m
      rwa [exitStep_gs] at this
    exact covd_mono c a b r _ _ v (fun z mm => by rw [ev]; exact mm) (h6 g m' v mv)
  · intro w hw hne
    rw [ev]; exact h7 w hw hne

theorem av_of_ancvis (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (p : PState W) (A : AncVis par0 y p) : AV c a b x r p := by
  have O := C.old
  have hxy : x ≠ y := by
    intro e; have := O.ab x; have := O.fwd; rw [e] at *; omega
  refine ⟨A x (Anc0.step (Anc0.refl x) C.ypar) hxy, ?_⟩
  intro w h1 h2 h3
  have c0e := O.c0eq
  have xb := O.ab x
  have wb := O.ab w
  have hwx : w ≠ x := fun e => by rw [e] at h3; omega
  have hlt : a w < a x ∧ b x < b w := by
    rcases O.lam w x with ⟨k1, k2⟩ | ⟨k1, k2⟩ | k | k
    · exact ⟨Nat.lt_of_le_of_ne k1 (fun e => hwx (O.ainj _ _ e)),
        Nat.lt_of_le_of_ne k2 (fun e => hwx (O.binj _ _ e.symm))⟩
    · omega
    · omega
    · omega
  have hax := ancx w hlt.1 hlt.2
  have hwy : w ≠ y := by
    intro e; have := O.fwd; rw [e] at hlt; omega
  exact A w (Anc0.step hax C.ypar) hwy

theorem cond_true_of_anc (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r u v : W)
    (C : Ctx c a b par0 x y r) (acc : PState W) (E : Env c a b par0 acc)
    (hPr : Pr b par0 y acc) (hPV : PV par0 y u acc) (hv : par0 v = some u)
    (hanc : Anc0 par0 v y) :
    (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true := by
  have O := C.old
  have hnv : v ∉ acc.s.vis := by
    intro m
    have h1 := anc_a O C.ypar (hPV v m hanc)
    have h2 := step_a O C.ypar hv
    omega
  have st := E.stamps v hnv
  have hav : a v ≤ a y := anc_a O C.ypar hanc
  have hc0 : c.c0 ≤ b v := by
    have c0e := O.c0eq
    by_cases e : v = y
    · rw [e]; have := O.ab y; have := O.fwd; omega
    · have h1 := anc_last C.ypar hanc e
      have h2 := contain O h1 (not_anc_y_x O C.ypar)
      omega
  unfold overlap
  rw [st.1, st.2, hPr.2.2.2]
  have := O.ab y
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨by omega, hc0⟩, hnv⟩

/-- all old kids of `z` meeting the window of `q` are visited in `q` -/
@[expose] def CovK (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (q : PState W) (z : W) : Prop :=
  ∀ v, par0 v = some z → c.c0 ≤ a v → a v ≤ q.s.chi → v ∈ q.s.vis

theorem covk_of_gs (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (q : PState W) (z : W) (h : CovAll c a b r q z) :
    CovK c a b par0 q z := by
  have O := C.old
  intro v hv hc0 _
  rcases h v (C.te0 v z hv) with m | m | m
  · exact m
  · have := O.ab v; omega
  · have := O.rx; have := O.ab x; have := O.c0eq; omega

theorem call_y (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (n : Nat) (acc : PState W) (E : Env c a b par0 acc) (hPr : Pr b par0 y acc)
    (A : AncVis par0 y acc) (hcnt : cnt c acc ≤ n) :
    Env c a b par0 (visit c n y acc) ∧ DnF c a b par0 x y r (visit c n y acc) ∧
      (∀ z ∈ (visit c n y acc).s.vis, z ∉ acc.s.vis → CovK c a b par0 (visit c n y acc) z) := by
  have O := C.old
  have hAV := av_of_ancvis c a b par0 x y r C ancx acc A
  have hch : acc.s.chi < b r := by rw [hPr.2.2.2]; exact O.ry.2
  have hgs : y ∈ acc.s.gs := by rw [hPr.1]; simp
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := visit_graph c a b par0 x y r C n y acc ⟨E, hAV, hch⟩ (Or.inr rfl)
    hPr.2.1 hgs (by rw [hPr.2.2.2]; exact Nat.le_refl _) hcnt
    (by intro g m; rw [hPr.1] at m; exact Or.inr (by simpa using m))
  refine ⟨visit_env c a b par0 C.hroot n y acc E hPr.2.1,
    ⟨c1, av_mono c a b x r _ _ (visit_vis_mono c n y acc) hAV, c2, c5, c4, ?_,
      fun w hw hne => visit_vis_mono c n y acc w (A w hw hne)⟩, ?_⟩
  · intro g m
    rcases c6 g m with e | e
    · rw [hPr.1] at e
      have : g = y := by simpa using e
      rw [this]; exact c4
    · exact e
  · intro z m nz
    apply covk_of_gs c a b par0 x y r C
    have mg := c8 z m nz
    rcases c6 z mg with e | e
    · rw [hPr.1] at e
      have : z = y := by simpa using e
      rw [this]; exact c4
    · exact e

/-- invariant of the child loop of a pristine-phase tree frame `u` -/
@[expose] def DInv (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r u : W) (n : Nat)
    (acc : PState W) : Prop :=
  Env c a b par0 acc ∧ u ∈ acc.s.vis ∧ AncVis par0 u acc ∧ cnt c acc ≤ n ∧
    ((Pr b par0 y acc ∧ PV par0 y u acc) ∨ DnF c a b par0 x y r acc)

theorem step_desc (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q))
    (u v : W) (hv : par0 v = some u) (acc : PState W) (h : DInv c a b par0 x y r u n acc) :
    DInv c a b par0 x y r u n (childStep c (visit c n) false u v acc) ∧
    (∀ z ∈ acc.s.vis, z ∈ (childStep c (visit c n) false u v acc).s.vis) ∧
    (DnF c a b par0 x y r acc → DnF c a b par0 x y r (childStep c (visit c n) false u v acc)) ∧
    ((Pr b par0 y acc ∧ PV par0 y u acc) → Anc0 par0 v y →
      DnF c a b par0 x y r (childStep c (visit c n) false u v acc)) := by
  obtain ⟨E, hu, AVu, hcnt, hcase⟩ := h
  unfold childStep
  simp only [Bool.false_eq_true, ite_false]
  by_cases hc : (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true
  · rw [if_pos hc]
    have hnv : v ∉ acc.s.vis := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
    have vm := visit_vis_mono c n v acc
    have Eq' := visit_env c a b par0 C.hroot n v acc E hnv
    have gen : Env c a b par0 (visit c n v acc) → (∀ z ∈ acc.s.vis, z ∈ (visit c n v acc).s.vis) →
        ((Pr b par0 y (visit c n v acc) ∧ PV par0 y u (visit c n v acc)) ∨
          DnF c a b par0 x y r (visit c n v acc)) →
        DInv c a b par0 x y r u n (visit c n v acc) := by
      intro e g d
      exact ⟨e, g u hu, fun w hw hne => g w (AVu w hw hne),
        Nat.le_trans (cnt_mono c _ _ g) hcnt, d⟩
    refine ⟨?_, vm, ?_, ?_⟩
    · rcases hcase with ⟨hPr, hPV⟩ | hD
      · by_cases hanc : Anc0 par0 v y
        · by_cases hvy : v = y
          · subst hvy
            have AV' := ancvis_child hv hu AVu
            obtain ⟨e1, d1, _⟩ := call_y c a b par0 x v r C ancx n acc E hPr AV' hcnt
            exact gen e1 vm (Or.inr d1)
          · have AV' := ancvis_child hv hu AVu
            have PV' : PV par0 y v acc := fun z hz hzy => Anc0.step (hPV z hz hzy) hv
            obtain ⟨e1, d1⟩ := ih v acc hanc hvy E hPr PV' hnv AV' hcnt
            exact gen e1 vm (Or.inr d1)
        · obtain ⟨p1, p2⟩ := visit_pristine c b par0 y n v acc hPr hanc hnv
          refine gen Eq' vm (Or.inl ⟨p1, fun z hz hzy => ?_⟩)
          rcases p2 z hz with e | e
          · exact hPV z e hzy
          · exact absurd (anc_trans e hzy) hanc
      · exact gen Eq' vm (Or.inr (dnf_tree c a b par0 x y r n v acc hD hnv))
    · intro hD; exact dnf_tree c a b par0 x y r n v acc hD hnv
    · rintro ⟨hPr, hPV⟩ hanc
      by_cases hvy : v = y
      · subst hvy
        exact (call_y c a b par0 x v r C ancx n acc E hPr (ancvis_child hv hu AVu) hcnt).2.1
      · have AV' := ancvis_child hv hu AVu
        have PV' : PV par0 y v acc := fun z hz hzy => Anc0.step (hPV z hz hzy) hv
        exact (ih v acc hanc hvy E hPr PV' hnv AV' hcnt).2
  · rw [if_neg hc]
    refine ⟨⟨E, hu, AVu, hcnt, hcase⟩, fun z m => m, fun d => d, ?_⟩
    rintro ⟨hPr, hPV⟩ hanc
    exact absurd (cond_true_of_anc c a b par0 x y r u v C acc E hPr hPV hv hanc) hc

theorem fold_desc (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q))
    (u : W) (kids : List W) (hk : ∀ k ∈ kids, par0 k = some u) :
    ∀ acc : PState W, DInv c a b par0 x y r u n acc →
      DInv c a b par0 x y r u n (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) ∧
      (DnF c a b par0 x y r acc →
        DnF c a b par0 x y r (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc)) ∧
      ((∃ k ∈ kids, Anc0 par0 k y) →
        DnF c a b par0 x y r (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc)) := by
  induction kids with
  | nil =>
    intro acc h
    exact ⟨h, fun d => d, fun ⟨k, mk, _⟩ => absurd mk (List.not_mem_nil)⟩
  | cons v rest ihk =>
    intro acc h
    simp only [List.foldl_cons]
    obtain ⟨s1, _, s3, s4⟩ := step_desc c a b par0 x y r C ancx n ih u v
      (hk v List.mem_cons_self) acc h
    obtain ⟨t1, t2, t3⟩ := ihk (fun k m => hk k (List.mem_cons_of_mem _ m)) _ s1
    refine ⟨t1, fun d => t2 (s3 d), ?_⟩
    rintro ⟨k, mk, hanc⟩
    rcases List.mem_cons.mp mk with e | m'
    · subst e
      rcases h.2.2.2.2 with hp | hd
      · exact t2 (s4 hp hanc)
      · exact t2 (s3 hd)
    · exact t3 ⟨k, m', hanc⟩

/-- Chain descent: a pristine tree frame on a strict ancestor of `y` enters `y` (the graph
    frame of `y` runs with its chain visited) and finishes in a `DnF` state. -/
theorem descent (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (u : W) (p : PState W), Anc0 par0 u y → u ≠ y → Env c a b par0 p →
      Pr b par0 y p → PV par0 y u p → u ∉ p.s.vis → AncVis par0 u p → cnt c p ≤ n →
      Env c a b par0 (visit c n u p) ∧ DnF c a b par0 x y r (visit c n u p) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ _ _ _ hnv _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hanc huy E hPr hPV hnv hAV hc
    obtain ⟨hgs, hyv, hpar, hchi⟩ := hPr
    have hng : u ∉ p.s.gs := by rw [hgs]; simpa using huy
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    have E1 := env_enter c a b par0 u p E hnv
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
      cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
    have hPr1 : Pr b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      refine ⟨?_, ?_, hpar, ?_⟩
      · show (enterStep c.t u p.s).gs = [y]; rw [enterStep_gs]; exact hgs
      · intro m
        rcases enterStep_vis_sub c.t u p.s y m with e | e
        · exact huy e.symm
        · exact hyv e
      · show (enterStep c.t u p.s).chi = b y; rw [enterStep_chi]; exact hchi
    have hPV1 : PV par0 y u (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro z hz hzy
      rcases enterStep_vis_sub c.t u p.s z hz with e | e
      · rw [e]; exact Anc0.refl u
      · exact hPV z e hzy
    have D0 : DInv c a b par0 x y r u n (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨E1, enterStep_visited c.t u p.s, fun w hw hne => grow w (hAV w hw hne),
        by omega, Or.inl ⟨hPr1, hPV1⟩⟩
    have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
      intro k m
      rw [← hpar]
      exact mem_kidsOf_par _ _ _ _ _ m
    obtain ⟨k, hk, hky⟩ := anc_child hanc huy
    have kin : k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
      mem_kidsOf_of _ _ _ _ _ (C.hvs k) (by rw [hpar]; exact hk)
    have F := fold_desc c a b par0 x y r C ancx n
      (fun w q h1 h2 h3 h4 h5 h6 h7 h8 => ih w q h1 h2 h3 h4 h5 h6 h7 h8) u _ kidsPar _ D0
    have hD := F.2.2 ⟨k, kin, hky⟩
    simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
    refine ⟨?_, ?_⟩
    · have := visit_env c a b par0 C.hroot (n + 1) u p E hnv
      simpa only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false] using this
    · exact dnf_exit c a b par0 x y r u _ hD

/-! ## Phase 2: tree frames cover their window kids -/

theorem visit_enters (c : Cfg W) (hvs : ∀ v, v ∈ c.vs) :
    ∀ (n : Nat) (u : W) (p : PState W), u ∉ p.s.vis → cnt c p ≤ n →
      u ∈ (visit c n u p).s.vis := by
  intro n
  induction n with
  | zero =>
    intro u p hnv hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hnv hc
    simp only [visit]
    split
    · show u ∈ (exitStep u _).vis
      rw [exitStep_vis]
      exact fold_vis_mono c (visit c n) (visit_vis_mono c n) _ u _ _ u (enterStep_visited c.t u p.s)
    · show u ∈ (exitStep u _).vis
      rw [exitStep_vis]
      exact fold_vis_mono c (visit c n) (visit_vis_mono c n) _ u _ _ u (enterStep_visited c.t u p.s)

/-- tree-loop invariant: environment, gs visited, `chi` fixed, fuel -/
def TI (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (chi0 n : Nat) (q : PState W) : Prop :=
  Env c a b par0 q ∧ GsVis q ∧ q.s.chi = chi0 ∧ cnt c q ≤ n

theorem step_cover (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (hroot : ∀ v, v ∈ c.gsucc c.root)
    (hvs : ∀ v, v ∈ c.vs) (chi0 n : Nat) (u v : W) (acc : PState W)
    (h : TI c a b par0 chi0 n acc) :
    TI c a b par0 chi0 n (childStep c (visit c n) false u v acc) ∧
    (∀ z ∈ acc.s.vis, z ∈ (childStep c (visit c n) false u v acc).s.vis) ∧
    ((a v ≤ chi0 ∧ c.c0 ≤ b v) → v ∈ (childStep c (visit c n) false u v acc).s.vis) := by
  obtain ⟨E, G, hchi, hcnt⟩ := h
  unfold childStep
  simp only [Bool.false_eq_true, ite_false]
  by_cases hc : (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true
  · rw [if_pos hc]
    have hnv : v ∉ acc.s.vis := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
    obtain ⟨s1, s2, _⟩ := visit_tree_stable c n v acc G hnv
    have vm := visit_vis_mono c n v acc
    refine ⟨⟨visit_env c a b par0 hroot n v acc E hnv, ?_, by rw [s1]; exact hchi,
      Nat.le_trans (cnt_mono c _ _ vm) hcnt⟩, vm, fun _ => ?_⟩
    · intro g m
      rw [s2] at m
      exact vm g (G g m)
    · exact visit_enters c hvs n v acc hnv hcnt
  · rw [if_neg hc]
    refine ⟨⟨E, G, hchi, hcnt⟩, fun z m => m, fun hw => ?_⟩
    by_cases hv : v ∈ acc.s.vis
    · exact hv
    · exfalso
      apply hc
      have st := E.stamps v hv
      unfold overlap
      rw [st.1, st.2, hchi]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hw.1, hw.2⟩, hv⟩

theorem fold_cover (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (hroot : ∀ v, v ∈ c.gsucc c.root)
    (hvs : ∀ v, v ∈ c.vs) (chi0 n : Nat) (u : W) (kids : List W) :
    ∀ acc : PState W, TI c a b par0 chi0 n acc →
      ∀ v ∈ kids, (a v ≤ chi0 ∧ c.c0 ≤ b v) →
        v ∈ (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.vis := by
  induction kids with
  | nil => intro acc _ v m; exact absurd m List.not_mem_nil
  | cons h rest ih =>
    intro acc hacc v mv hw
    simp only [List.foldl_cons]
    obtain ⟨t1, t2, t3⟩ := step_cover c a b par0 hroot hvs chi0 n u h acc hacc
    rcases List.mem_cons.mp mv with e | m'
    · subst e
      exact fold_vis_mono c (visit c n) (visit_vis_mono c n) false u rest _ v (t3 hw)
    · exact ih _ t1 v m' hw

/-- a Dn-mode tree frame visits every old child of `u` that meets the (fixed) window -/
theorem tree_cover (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (hroot : ∀ v, v ∈ c.gsucc c.root)
    (hvs : ∀ v, v ∈ c.vs) : ∀ (n : Nat) (u : W) (p : PState W),
    Env c a b par0 p → GsVis p → u ∉ p.s.vis → cnt c p ≤ n →
    ∀ v, par0 v = some u → (a v ≤ p.s.chi ∧ c.c0 ≤ b v) → v ∈ (visit c n u p).s.vis := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ hnv hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p E G hnv hc v hv hw
    by_cases hvp : v ∈ p.s.vis
    · exact visit_vis_mono c (n + 1) u p v hvp
    · have hng : u ∉ p.s.gs := fun m => hnv (G u m)
      have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
      have hvg : v ∉ p.s.gs := fun m => hvp (G v m)
      have hpar : p.par v = some u := E.pi2 v u hv hnv hvp hvg
      have E1 := env_enter c a b par0 u p E hnv
      have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
      have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
        cnt_lt c p _ u (hvs u) hnv grow (enterStep_visited c.t u p.s)
      have G1 : GsVis (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
        intro g m
        have m' : g ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
        exact grow g (G g m')
      have kin : v ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
        mem_kidsOf_of _ _ _ _ _ (hvs v) hpar
      have F := fold_cover c a b par0 hroot hvs p.s.chi n u _ _
        ⟨E1, G1, enterStep_chi c.t u p.s, by omega⟩ v kin hw
      simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false]
      show v ∈ (exitStep u _).vis
      rw [exitStep_vis]
      exact F

theorem kidsOf_sorted (vs : List W) (pre : W → Nat) (par : W → Option W) (u : W) :
    (kidsOf vs pre par u).Pairwise (fun p q => pre p ≤ pre q) := by
  unfold kidsOf sortPre
  have := List.pairwise_mergeSort (le := fun p q => decide (pre p ≤ pre q))
    (by intro a b c h1 h2; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (vs.filter (fun v => decide (par v = some u)))
  exact this.imp (fun h => by simpa using h)

theorem fold_desc_cover (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q))
    (u : W) (spre : W → Nat) (kids : List W) (hk : ∀ k ∈ kids, par0 k = some u) :
    kids.Pairwise (fun p q => spre p ≤ spre q) →
    ∀ acc : PState W, DInv c a b par0 x y r u n acc →
      (∀ w ∈ kids, w ∉ acc.s.vis → spre w = a w) → (∃ k ∈ kids, Anc0 par0 k y) →
      ∀ v ∈ kids, c.c0 ≤ a v →
        a v ≤ (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.chi →
        v ∈ (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.vis := by
  have O := C.old
  have c0e := O.c0eq
  induction kids with
  | nil => intro _ _ _ _ ⟨k, mk, _⟩; exact absurd mk List.not_mem_nil
  | cons h rest ihk =>
    intro hsort acc hD hs hex v mv hc0 hav
    by_cases hdn : DnF c a b par0 x y r acc
    · have hst := fold_tree_stable c n (visit_tree_stable c n) u (h :: rest) acc hdn.2.2.2.1
      have hav' : a v ≤ acc.s.chi := by rw [← hst.1]; exact hav
      exact fold_cover c a b par0 C.hroot C.hvs acc.s.chi n u (h :: rest) acc
        ⟨hD.1, hdn.2.2.2.1, rfl, hD.2.2.2.1⟩ v mv ⟨hav', by have := O.ab v; omega⟩
    simp only [List.foldl_cons] at hav ⊢
    have hkr : ∀ k ∈ rest, par0 k = some u := fun k m => hk k (List.mem_cons_of_mem _ m)
    obtain ⟨s1, s2, s3, s4⟩ := step_desc c a b par0 x y r C ancx n ih u h
      (hk h List.mem_cons_self) acc hD
    obtain ⟨hPr, hPV⟩ : Pr b par0 y acc ∧ PV par0 y u acc := by
      rcases hD.2.2.2.2 with hh | hh
      · exact hh
      · exact absurd hh hdn
    have hs1 : ∀ w ∈ rest, w ∉ (childStep c (visit c n) false u h acc).s.vis → spre w = a w :=
      fun w m nv => hs w (List.mem_cons_of_mem _ m) (fun mm => nv (s2 w mm))
    have hsr := (List.pairwise_cons.mp hsort).2
    by_cases hanc : Anc0 par0 h y
    · have hd1 := s4 ⟨hPr, hPV⟩ hanc
      have hst := fold_tree_stable c n (visit_tree_stable c n) u rest _ hd1.2.2.2.1
      rcases List.mem_cons.mp mv with e | m'
      · subst e
        by_cases hvy : v = y
        · have hy1 := hd1.2.2.1
          rw [← hvy] at hy1
          exact fold_vis_mono c (visit c n) (visit_vis_mono c n) false u rest _ v hy1
        · exfalso
          have h1 := anc_last C.ypar hanc hvy
          have h2 := contain O h1 (not_anc_y_x O C.ypar)
          have := O.ab x
          omega
      · have hav' : a v ≤ (childStep c (visit c n) false u h acc).s.chi := by
          rw [← hst.1]; exact hav
        exact fold_cover c a b par0 C.hroot C.hvs _ n u rest _
          ⟨s1.1, hd1.2.2.2.1, rfl, s1.2.2.2.1⟩ v m' ⟨hav', by have := O.ab v; omega⟩
    · have hex' : ∃ k ∈ rest, Anc0 par0 k y := by
        obtain ⟨k, mk, hky⟩ := hex
        rcases List.mem_cons.mp mk with e | m'
        · subst e; exact absurd hky hanc
        · exact ⟨k, m', hky⟩
      rcases List.mem_cons.mp mv with e | m'
      · subst e
        by_cases hvis : v ∈ acc.s.vis
        · exact fold_vis_mono c (visit c n) (visit_vis_mono c n) false u rest _ v (s2 v hvis)
        · exfalso
          obtain ⟨k, mk, hky⟩ := hex'
          have hkv : k ∉ acc.s.vis := by
            intro m
            have h1 := anc_a O C.ypar (hPV k m hky)
            have h2 := step_a O C.ypar (hkr k mk)
            omega
          have e1 := hs v List.mem_cons_self hvis
          have e2 := hs k (List.mem_cons_of_mem _ mk) hkv
          have e3 := (List.pairwise_cons.mp hsort).1 k mk
          rw [e1, e2] at e3
          by_cases hky' : k = y
          · rw [hky'] at mk
            have hu := hkr y mk
            rw [C.ypar] at hu
            have hux : x = u := Option.some.inj hu
            have hvy : v ≠ y := fun e => hanc (by rw [e]; exact Anc0.refl y)
            have hn := O.nest v u (hk v List.mem_cons_self) hvy
            have := O.ab v
            rw [← hux] at hn
            omega
          · have h1 := anc_last C.ypar hky hky'
            have h2 := anc_a O C.ypar h1
            have := O.ab x
            omega
      · exact ihk hkr hsr _ s1 hs1 hex' v m' hc0 hav

/-- chain frames also visit all their old kids that meet the final window -/
theorem descent_cover (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (n : Nat) (u : W) (p : PState W) (hanc : Anc0 par0 u y) (huy : u ≠ y)
    (E : Env c a b par0 p) (hPr : Pr b par0 y p) (hPV : PV par0 y u p) (hnv : u ∉ p.s.vis)
    (hAV : AncVis par0 u p) (hc : cnt c p ≤ n + 1) :
    ∀ v, par0 v = some u → c.c0 ≤ a v → a v ≤ (visit c (n + 1) u p).s.chi →
      v ∈ (visit c (n + 1) u p).s.vis := by
  have O := C.old
  obtain ⟨hgs, hyv, hpar, hchi⟩ := hPr
  have hPr' : Pr b par0 y p := ⟨hgs, hyv, hpar, hchi⟩
  have hng : u ∉ p.s.gs := by rw [hgs]; simpa using huy
  have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
  have E1 := env_enter c a b par0 u p E hnv
  have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
  have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
    cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
  have hPr1 : Pr b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
    refine ⟨?_, ?_, hpar, ?_⟩
    · show (enterStep c.t u p.s).gs = [y]; rw [enterStep_gs]; exact hgs
    · intro m
      rcases enterStep_vis_sub c.t u p.s y m with e | e
      · exact huy e.symm
      · exact hyv e
    · show (enterStep c.t u p.s).chi = b y; rw [enterStep_chi]; exact hchi
  have hPV1 : PV par0 y u (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
    intro z hz hzy
    rcases enterStep_vis_sub c.t u p.s z hz with e | e
    · rw [e]; exact Anc0.refl u
    · exact hPV z e hzy
  have D0 : DInv c a b par0 x y r u n (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
    ⟨E1, enterStep_visited c.t u p.s, fun w hw hne => grow w (hAV w hw hne),
      by omega, Or.inl ⟨hPr1, hPV1⟩⟩
  have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
    intro k m
    rw [← hpar]
    exact mem_kidsOf_par _ _ _ _ _ m
  obtain ⟨k, hk, hky⟩ := anc_child hanc huy
  have kin : k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
    mem_kidsOf_of _ _ _ _ _ (C.hvs k) (by rw [hpar]; exact hk)
  intro v hv hc0 hav
  have vin : v ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
    mem_kidsOf_of _ _ _ _ _ (C.hvs v) (by rw [hpar]; exact hv)
  simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false] at hav ⊢
  show v ∈ (exitStep u _).vis
  rw [exitStep_vis]
  have hav' : a v ≤ (List.foldl (fun q v => childStep c (visit c n) false u v q)
      (⟨enterStep c.t u p.s, p.par⟩ : PState W)
      (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)).s.chi := by
    have : a v ≤ (exitStep u _).chi := hav
    rwa [exitStep_chi] at this
  exact fold_desc_cover c a b par0 x y r C ancx n
    (fun w q h1 h2 h3 h4 h5 h6 h7 h8 => descent c a b par0 x y r C ancx n w q h1 h2 h3 h4 h5 h6 h7 h8)
    u (enterStep c.t u p.s).pre _ kidsPar (kidsOf_sorted _ _ _ _) _ D0
    (fun w _ nv => (E1.stamps w nv).1) ⟨k, kin, hky⟩ v vin hc0 hav'

theorem fold_cover_all (c : Cfg W) (a b : W → Nat) (par0 : W → Option W)
    (hroot : ∀ v, v ∈ c.gsucc c.root) (hvs : ∀ v, v ∈ c.vs) (chi0 n : Nat)
    (ih : ∀ (w : W) (q : PState W), Env c a b par0 q → GsVis q → w ∉ q.s.vis → cnt c q ≤ n →
      ∀ z ∈ (visit c n w q).s.vis, z ∉ q.s.vis → ∀ v, par0 v = some z →
        (a v ≤ q.s.chi ∧ c.c0 ≤ b v) → v ∈ (visit c n w q).s.vis)
    (u : W) (kids : List W) :
    ∀ acc : PState W, TI c a b par0 chi0 n acc →
      ∀ z ∈ (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.vis,
        z ∉ acc.s.vis → ∀ v, par0 v = some z → (a v ≤ chi0 ∧ c.c0 ≤ b v) →
        v ∈ (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.vis := by
  induction kids with
  | nil => intro acc _ z m nz; exact absurd m nz
  | cons h rest ihk =>
    intro acc hacc z mz nz v hv hw
    simp only [List.foldl_cons] at mz ⊢
    obtain ⟨t1, t2, _⟩ := step_cover c a b par0 hroot hvs chi0 n u h acc hacc
    by_cases hz1 : z ∈ (childStep c (visit c n) false u h acc).s.vis
    · -- entered during the head step
      have : v ∈ (childStep c (visit c n) false u h acc).s.vis := by
        unfold childStep at hz1 ⊢
        simp only [Bool.false_eq_true, ite_false] at hz1 ⊢
        by_cases hc : (overlap c acc.s h && decide (h ∉ acc.s.vis)) = true
        · rw [if_pos hc] at hz1 ⊢
          have hnv : h ∉ acc.s.vis := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
          have := ih h acc hacc.1 hacc.2.1 hnv hacc.2.2.2 z hz1 nz v hv
            ⟨by rw [hacc.2.2.1]; exact hw.1, hw.2⟩
          exact this
        · rw [if_neg hc] at hz1; exact absurd hz1 nz
      exact fold_vis_mono c (visit c n) (visit_vis_mono c n) false u rest _ v this
    · exact ihk _ t1 z mz hz1 v hv hw

/-- Dn-mode tree frames cover the window kids of every vertex they enter -/
theorem tree_cover_all (c : Cfg W) (a b : W → Nat) (par0 : W → Option W)
    (hroot : ∀ v, v ∈ c.gsucc c.root) (hvs : ∀ v, v ∈ c.vs) : ∀ (n : Nat) (u : W) (p : PState W),
    Env c a b par0 p → GsVis p → u ∉ p.s.vis → cnt c p ≤ n →
    ∀ z ∈ (visit c n u p).s.vis, z ∉ p.s.vis → ∀ v, par0 v = some z →
      (a v ≤ p.s.chi ∧ c.c0 ≤ b v) → v ∈ (visit c n u p).s.vis := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ hnv hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p E G hnv hc z mz nz v hv hw
    have hng : u ∉ p.s.gs := fun m => hnv (G u m)
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    have E1 := env_enter c a b par0 u p E hnv
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
      cnt_lt c p _ u (hvs u) hnv grow (enterStep_visited c.t u p.s)
    have G1 : GsVis (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro g m
      have m' : g ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
      exact grow g (G g m')
    by_cases hz1 : z ∈ (enterStep c.t u p.s).vis
    · rcases enterStep_vis_sub c.t u p.s z hz1 with e | e
      · subst e
        exact tree_cover c a b par0 hroot hvs (n + 1) z p E G hnv hc v hv hw
      · exact absurd e nz
    · have F := fold_cover_all c a b par0 hroot hvs p.s.chi n
        (fun w q h1 h2 h3 h4 => ih w q h1 h2 h3 h4) u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _
        ⟨E1, G1, enterStep_chi c.t u p.s, by omega⟩
      simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false] at mz ⊢
      have mz' : z ∈ (List.foldl (fun q v => childStep c (visit c n) false u v q)
          (⟨enterStep c.t u p.s, p.par⟩ : PState W)
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)).s.vis := by
        have : z ∈ (exitStep u _).vis := mz
        rwa [exitStep_vis] at this
      show v ∈ (exitStep u _).vis
      rw [exitStep_vis]
      exact F z mz' hz1 v hv hw

/-! ## Universal cover of entered vertices -/

theorem anc_cmp {par0 : W → Option W} {p q z : W} (hq : Anc0 par0 q z) :
    Anc0 par0 p z → Anc0 par0 p q ∨ Anc0 par0 q p := by
  induction hq generalizing p with
  | refl => intro h; exact Or.inl h
  | @step m b hqm hb ih =>
    intro hp
    cases hp with
    | refl => exact Or.inr (Anc0.step hqm hb)
    | step hpm' hb' =>
      rw [hb] at hb'
      have e := Option.some.inj hb'
      rw [← e] at hpm'
      exact ih hpm'

theorem na_head (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (u h : W) (acc : PState W) (spre : W → Nat) (rest : List W)
    (hPV : PV par0 y u acc) (hkr : ∀ k ∈ rest, par0 k = some u)
    (hex : ∃ k ∈ rest, Anc0 par0 k y) (hsorted : ∀ k ∈ rest, spre h ≤ spre k)
    (hsh : spre h = a h) (hsr : ∀ k ∈ rest, k ∉ acc.s.vis → spre k = a k) :
    u = x ∨ a h ≤ a x := by
  have O := C.old
  obtain ⟨k, mk, hky⟩ := hex
  have hkv : k ∉ acc.s.vis := by
    intro m
    have h1 := anc_a O C.ypar (hPV k m hky)
    have h2 := step_a O C.ypar (hkr k mk)
    omega
  have e3 := hsorted k mk
  rw [hsh, hsr k mk hkv] at e3
  by_cases hky' : k = y
  · left
    have hu := hkr k mk
    rw [hky', C.ypar] at hu
    exact (Option.some.inj hu).symm
  · right
    have h1 := anc_last C.ypar hky hky'
    have h2 := anc_a O C.ypar h1
    omega

theorem na_below (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x)
    (u h : W) (hh : par0 h = some u) (hna : ¬ Anc0 par0 h y) (hb : u = x ∨ a h ≤ a x) :
    b h < c.c0 := by
  have O := C.old
  have c0e := O.c0eq
  have hhy : h ≠ y := fun e => hna (by rw [e]; exact Anc0.refl y)
  rcases hb with e | hle
  · rw [e] at hh
    have := (O.nest h x hh hhy).2
    omega
  · have hxy : ¬ Anc0 par0 h x := fun hh' => hna (Anc0.step hh' C.ypar)
    have hhx : h ≠ x := fun e => hna (by rw [e]; exact Anc0.step (Anc0.refl x) C.ypar)
    have xb := O.ab x
    have hb' := O.ab h
    rcases O.lam h x with ⟨k1, k2⟩ | ⟨k1, k2⟩ | k | k
    · exfalso
      exact hxy (ancx h (Nat.lt_of_le_of_ne k1 (fun e => hhx (O.ainj _ _ e)))
        (Nat.lt_of_le_of_ne k2 (fun e => hhx (O.binj _ _ e.symm))))
    · exfalso
      exact hhx (O.ainj _ _ (Nat.le_antisymm hle k1))
    · omega
    · omega

theorem fold_desc_U (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q) ∧
        (∀ z ∈ (visit c n w q).s.vis, z ∉ q.s.vis → CovK c a b par0 (visit c n w q) z))
    (u : W) (hu_anc : Anc0 par0 u y) (hu_ne : u ≠ y)
    (spre : W → Nat) (kids : List W) (hk : ∀ k ∈ kids, par0 k = some u) :
    kids.Pairwise (fun p q => spre p ≤ spre q) →
    ∀ acc : PState W, DInv c a b par0 x y r u n acc →
      (∀ w ∈ kids, w ∉ acc.s.vis → spre w = a w) → (∃ k ∈ kids, Anc0 par0 k y) →
      ∀ z ∈ (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc).s.vis,
        z ∉ acc.s.vis →
        CovK c a b par0 (kids.foldl (fun q v => childStep c (visit c n) false u v q) acc) z := by
  have O := C.old
  have c0e := O.c0eq
  have ih2 : ∀ (w : W) (q : PState W), Anc0 par0 w y → w ≠ y → Env c a b par0 q → Pr b par0 y q →
      PV par0 y w q → w ∉ q.s.vis → AncVis par0 w q → cnt c q ≤ n →
      Env c a b par0 (visit c n w q) ∧ DnF c a b par0 x y r (visit c n w q) :=
    fun w q h1 h2 h3 h4 h5 h6 h7 h8 => ⟨(ih w q h1 h2 h3 h4 h5 h6 h7 h8).1,
      (ih w q h1 h2 h3 h4 h5 h6 h7 h8).2.1⟩
  induction kids with
  | nil => intro _ _ _ _ ⟨k, mk, _⟩; exact absurd mk List.not_mem_nil
  | cons h rest ihk =>
    intro hsort acc hD hs hex z mz nz
    by_cases hdn : DnF c a b par0 x y r acc
    · have hst := fold_tree_stable c n (visit_tree_stable c n) u (h :: rest) acc hdn.2.2.2.1
      intro v hv hc0 hav
      have hav2 : a v ≤ acc.s.chi := by rw [← hst.1]; exact hav
      exact fold_cover_all c a b par0 C.hroot C.hvs acc.s.chi n
        (fun w q h1 h2 h3 h4 => tree_cover_all c a b par0 C.hroot C.hvs n w q h1 h2 h3 h4) u
        (h :: rest) acc ⟨hD.1, hdn.2.2.2.1, rfl, hD.2.2.2.1⟩ z mz nz v hv
        ⟨hav2, by have := O.ab v; omega⟩
    have hkr : ∀ k ∈ rest, par0 k = some u := fun k m => hk k (List.mem_cons_of_mem _ m)
    obtain ⟨s1, s2, s3, s4⟩ := step_desc c a b par0 x y r C ancx n ih2 u h
      (hk h List.mem_cons_self) acc hD
    obtain ⟨hPr, hPV⟩ : Pr b par0 y acc ∧ PV par0 y u acc := by
      rcases hD.2.2.2.2 with hh | hh
      · exact hh
      · exact absurd hh hdn
    have hs1 : ∀ w ∈ rest, w ∉ (childStep c (visit c n) false u h acc).s.vis → spre w = a w :=
      fun w m nv => hs w (List.mem_cons_of_mem _ m) (fun mm => nv (s2 w mm))
    have hsr := (List.pairwise_cons.mp hsort).2
    simp only [List.foldl_cons] at mz ⊢
    have hres : ∀ v, v ∈ (childStep c (visit c n) false u h acc).s.vis →
        v ∈ (rest.foldl (fun q v => childStep c (visit c n) false u v q)
          (childStep c (visit c n) false u h acc)).s.vis :=
      fun v m => fold_vis_mono c (visit c n) (visit_vis_mono c n) false u rest _ v m
    by_cases hanc : Anc0 par0 h y
    · have hd1 := s4 ⟨hPr, hPV⟩ hanc
      have hst := fold_tree_stable c n (visit_tree_stable c n) u rest _ hd1.2.2.2.1
      have Ucall : ∀ z ∈ (childStep c (visit c n) false u h acc).s.vis, z ∉ acc.s.vis →
          CovK c a b par0 (childStep c (visit c n) false u h acc) z := by
        have hc := cond_true_of_anc c a b par0 x y r u h C acc hD.1 hPr hPV
          (hk h List.mem_cons_self) hanc
        have hnv : h ∉ acc.s.vis := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
        have hAV2 := ancvis_child (hk h List.mem_cons_self) hD.2.1 hD.2.2.1
        have hPV2 : PV par0 y h acc := fun z hz hzy =>
          Anc0.step (hPV z hz hzy) (hk h List.mem_cons_self)
        unfold childStep
        simp only [Bool.false_eq_true, ite_false]
        rw [if_pos hc]
        by_cases hvy : h = y
        · subst hvy
          exact (call_y c a b par0 x h r C ancx n acc hD.1 hPr hAV2 hD.2.2.2.1).2.2
        · exact (ih h acc hanc hvy hD.1 hPr hPV2 hnv hAV2 hD.2.2.2.1).2.2
      by_cases hz1 : z ∈ (childStep c (visit c n) false u h acc).s.vis
      · intro v hv hc0 hav
        have hav2 : a v ≤ (childStep c (visit c n) false u h acc).s.chi := by
          rw [← hst.1]; exact hav
        exact hres v (Ucall z hz1 nz v hv hc0 hav2)
      · intro v hv hc0 hav
        have hav2 : a v ≤ (childStep c (visit c n) false u h acc).s.chi := by
          rw [← hst.1]; exact hav
        obtain ⟨E1, _, _, hc1, _⟩ := s1
        exact fold_cover_all c a b par0 C.hroot C.hvs _ n
          (fun w q h1 h2 h3 h4 => tree_cover_all c a b par0 C.hroot C.hvs n w q h1 h2 h3 h4) u rest _
          ⟨E1, hd1.2.2.2.1, rfl, hc1⟩ z mz hz1 v hv ⟨hav2, by have := O.ab v; omega⟩
    · have hex2 : ∃ k ∈ rest, Anc0 par0 k y := by
        obtain ⟨k, mk, hky⟩ := hex
        rcases List.mem_cons.mp mk with e | m2
        · subst e; exact absurd hky hanc
        · exact ⟨k, m2, hky⟩
      by_cases hz1 : z ∈ (childStep c (visit c n) false u h acc).s.vis
      · have hcond : (overlap c acc.s h && decide (h ∉ acc.s.vis)) = true := by
          refine Classical.byContradiction fun hcn => ?_
          have : childStep c (visit c n) false u h acc = acc := by
            unfold childStep
            simp only [Bool.false_eq_true, ite_false]
            rw [if_neg hcn]
          rw [this] at hz1
          exact nz hz1
        have hnv : h ∉ acc.s.vis := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact hcond.2
        have hcs : childStep c (visit c n) false u h acc = visit c n h acc := by
          unfold childStep
          simp only [Bool.false_eq_true, ite_false]
          rw [if_pos hcond]
        rw [hcs] at hz1
        obtain ⟨_, p2⟩ := visit_pristine c b par0 y n h acc hPr hanc hnv
        have hzd : Anc0 par0 h z := by
          rcases p2 z hz1 with e | e
          · exact absurd e nz
          · exact e
        have hb := na_below c a b par0 x y r C ancx u h (hk h List.mem_cons_self) hanc
          (na_head c a b par0 x y r C u h acc spre rest hPV hkr hex2
            (fun k mk => (List.pairwise_cons.mp hsort).1 k mk)
            (hs h List.mem_cons_self hnv) (fun k mk nv => hs k (List.mem_cons_of_mem _ mk) nv))
        have hnyz : ¬ Anc0 par0 y z := by
          intro hyz
          rcases anc_cmp hzd hyz with h1 | h1
          · cases h1 with
            | refl => exact hanc (Anc0.refl y)
            | step h2 hb2 =>
              rw [hk h List.mem_cons_self] at hb2
              have e := Option.some.inj hb2
              rw [← e] at h2
              have := anc_a O C.ypar h2
              have := anc_a O C.ypar hu_anc
              exact hu_ne (O.ainj _ _ (by omega))
          · exact hanc h1
        have hbz := (contain O hzd hnyz).2
        intro v hv hc0 _
        exfalso
        have hvy : v ≠ y := by
          intro e
          rw [e, C.ypar] at hv
          have ex := Option.some.inj hv
          exact hanc (by rw [← ex] at hzd; exact Anc0.step hzd C.ypar)
        have := (O.nest v z hv hvy).2
        have := O.ab v
        omega
      · intro v hv hc0 hav
        exact ihk hkr hsr _ s1 hs1 hex2 z mz hz1 v hv hc0 hav

/-- Chain descent with the universal cover: every vertex entered by the run covers its
    window kids (w.r.t. the final `chi`). -/
theorem descentU (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (ancx : ∀ w, a w < a x → b x < b w → Anc0 par0 w x) :
    ∀ (n : Nat) (u : W) (p : PState W), Anc0 par0 u y → u ≠ y → Env c a b par0 p →
      Pr b par0 y p → PV par0 y u p → u ∉ p.s.vis → AncVis par0 u p → cnt c p ≤ n →
      Env c a b par0 (visit c n u p) ∧ DnF c a b par0 x y r (visit c n u p) ∧
        (∀ z ∈ (visit c n u p).s.vis, z ∉ p.s.vis → CovK c a b par0 (visit c n u p) z) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ _ _ _ hnv _ hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hanc huy E hPr hPV hnv hAV hc
    obtain ⟨hD1, hD2⟩ := descent c a b par0 x y r C ancx (n + 1) u p hanc huy E hPr hPV hnv hAV hc
    refine ⟨hD1, hD2, ?_⟩
    have O := C.old
    obtain ⟨hgs, hyv, hpar, hchi⟩ := hPr
    have hPr' : Pr b par0 y p := ⟨hgs, hyv, hpar, hchi⟩
    have hng : u ∉ p.s.gs := by rw [hgs]; simpa using huy
    have hgf : decide (u ∈ p.s.gs) = false := decide_eq_false hng
    have E1 := env_enter c a b par0 u p E hnv
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c (⟨enterStep c.t u p.s, p.par⟩ : PState W) < cnt c p :=
      cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
    have hPr1 : Pr b par0 y (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      refine ⟨?_, ?_, hpar, ?_⟩
      · show (enterStep c.t u p.s).gs = [y]; rw [enterStep_gs]; exact hgs
      · intro m
        rcases enterStep_vis_sub c.t u p.s y m with e | e
        · exact huy e.symm
        · exact hyv e
      · show (enterStep c.t u p.s).chi = b y; rw [enterStep_chi]; exact hchi
    have hPV1 : PV par0 y u (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro z hz hzy
      rcases enterStep_vis_sub c.t u p.s z hz with e | e
      · rw [e]; exact Anc0.refl u
      · exact hPV z e hzy
    have D0 : DInv c a b par0 x y r u n (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨E1, enterStep_visited c.t u p.s, fun w hw hne => grow w (hAV w hw hne),
        by omega, Or.inl ⟨hPr1, hPV1⟩⟩
    have kidsPar : ∀ k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u, par0 k = some u := by
      intro k m
      rw [← hpar]
      exact mem_kidsOf_par _ _ _ _ _ m
    obtain ⟨k, hk, hky⟩ := anc_child hanc huy
    have kin : k ∈ kidsOf c.vs (enterStep c.t u p.s).pre p.par u :=
      mem_kidsOf_of _ _ _ _ _ (C.hvs k) (by rw [hpar]; exact hk)
    intro z mz nz
    by_cases hz1 : z ∈ (enterStep c.t u p.s).vis
    · rcases enterStep_vis_sub c.t u p.s z hz1 with e | e
      · subst e
        exact descent_cover c a b par0 x y r C ancx n z p hanc huy E hPr' hPV hnv hAV hc
      · exact absurd e nz
    · have mz2 : z ∈ (List.foldl (fun q v => childStep c (visit c n) false u v q)
          (⟨enterStep c.t u p.s, p.par⟩ : PState W)
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)).s.vis := by
        simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false] at mz
        have : z ∈ (exitStep u _).vis := mz
        rwa [exitStep_vis] at this
      have F := fold_desc_U c a b par0 x y r C ancx n ih u hanc huy (enterStep c.t u p.s).pre _
        kidsPar (kidsOf_sorted _ _ _ _) _ D0 (fun w _ nv => (E1.stamps w nv).1) ⟨k, kin, hky⟩
        z mz2 hz1
      intro v hv hc0 hav
      simp only [visit, enterStep_gs, hgf, Bool.false_eq_true, ite_false] at hav ⊢
      have hav2 : a v ≤ (List.foldl (fun q v => childStep c (visit c n) false u v q)
          (⟨enterStep c.t u p.s, p.par⟩ : PState W)
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)).s.chi := by
        have : a v ≤ (exitStep u _).chi := hav
        rwa [exitStep_chi] at this
      show v ∈ (exitStep u _).vis
      rw [exitStep_vis]
      exact F v hv hc0 hav2

end LNF.Reducible.DfsIns
