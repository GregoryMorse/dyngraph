module

public import LNF.Reducible.DfsInsertionCorrect
public import LNF.Reducible.DfsInsertionSemantics

public section

/-! Graph-search frames of the insertion model.  Static context, the environment invariant
    carried through the recursion, and (here) the preservation of the invariant "children of
    unvisited, unqueued vertices stay put" (`PI2`). -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- static hypotheses of an insertion instance -/
structure Ctx (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W) : Prop where
  old : OldFacts a b par0 c.c0 x y r
  t_eq : c.t = y
  hvs : ∀ v, v ∈ c.vs
  hroot : ∀ v, v ∈ c.gsucc c.root
  nofwd : ∀ u v, v ∈ c.gsucc u → (u = x ∧ v = y) ∨ ¬ b u < a v
  ypar : par0 y = some x
  te0 : ∀ v w, par0 v = some w → v ∈ c.gsucc w

/-- unvisited, unqueued vertices keep their (initial) parent when that parent is unvisited -/
@[expose] def PI2 (par0 : W → Option W) (q : PState W) : Prop :=
  ∀ v w, par0 v = some w → w ∉ q.s.vis → v ∉ q.s.vis → v ∉ q.s.gs → q.par v = some w

theorem enterStep_gs (t u : W) (s : IState W) : (enterStep t u s).gs = s.gs := by
  unfold enterStep; split <;> rfl

theorem exitStep_gs (u : W) (s : IState W) : (exitStep u s).gs = s.gs := by
  unfold exitStep; split <;> rfl

theorem childStep_pi2 (c : Cfg W) (par0 : W → Option W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, PI2 par0 q → PI2 par0 (rec v q)) (g : Bool) (u v : W) (q : PState W)
    (h : PI2 par0 q) : PI2 par0 (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact hrec v q h
    · exact h
  · simp only [ite_true]
    split
    · apply hrec
      intro x w m nw nx ng
      have ng' : x ∉ q.s.gs := fun mm => ng (List.mem_cons_of_mem _ mm)
      have hxv : x ≠ v := fun e => ng (e ▸ List.mem_cons_self)
      show setPar q.par v u x = some w
      unfold setPar
      simp only [hxv, ite_false]
      exact h x w m nw nx ng'
    · exact h

theorem fold_pi2 (c : Cfg W) (par0 : W → Option W) (f : W → PState W → PState W)
    (hf : ∀ v q, PI2 par0 q → PI2 par0 (f v q)) (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, PI2 par0 acc →
      PI2 par0 (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc h; exact h
  | cons v rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih _ (childStep_pi2 c par0 f hf g u v acc h)

theorem visit_pi2 (c : Cfg W) (par0 : W → Option W) : ∀ (n : Nat) (u : W) (p : PState W),
    PI2 par0 p → PI2 par0 (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p h; exact h
  | succ n ih =>
    intro u p h
    simp only [visit]
    have h1 : PI2 par0 (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
      intro v w m nw nv ng
      rw [enterStep_gs] at ng
      exact h v w m (fun mem => nw (enterStep_vis c.t u p.s w mem))
        (fun mem => nv (enterStep_vis c.t u p.s v mem)) ng
    have pexit : ∀ q : PState W, PI2 par0 q → PI2 par0 (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q hq v w m nw nv ng
      rw [exitStep_vis] at nw nv
      rw [exitStep_gs] at ng
      exact hq v w m nw nv ng
    split
    · have h2 : PI2 par0 (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
        intro v w m nw nv ng
        have hwu : w ≠ u := fun e => nw (e ▸ enterStep_visited c.t u p.s)
        have := h1 v w m nw nv ng
        show clearKids c.root p.par u v = some w
        unfold clearKids
        have hne : ¬ p.par v = some u := by
          intro e; rw [this] at e; exact hwu (Option.some.inj e)
        simp only [hne, ite_false]
        exact this
      exact pexit _ (fold_pi2 c par0 (visit c n) ih _ u (c.gsucc u) _ h2)
    · exact pexit _ (fold_pi2 c par0 (visit c n) ih _ u _ _ h1)


theorem enterStep_vis_sub (t u : W) (s : IState W) (z : W) (m : z ∈ (enterStep t u s).vis) :
    z = u ∨ z ∈ s.vis := by
  unfold enterStep at m
  split at m <;> simp at m <;> exact m

/-! ## Environment invariant and the pull step -/

/-- invariants carried through every call of the insertion run (relative to old stamps `a`,`b`) -/
structure Env (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (p : PState W) : Prop where
  good : Good c.c0 p
  stamps : ∀ v, v ∉ p.s.vis → p.s.pre v = a v ∧ p.s.post v = b v
  chilo : b c.t ≤ p.s.chi
  pi : PI c.root par0 p
  te : TE c p
  pi2 : PI2 par0 p

/-- chain vertices (containing `c0` inside `T(r)`) and `x` are visited -/
@[expose] def AV (c : Cfg W) (a b : W → Nat) (x r : W) (p : PState W) : Prop :=
  x ∈ p.s.vis ∧ ∀ w, a r ≤ a w → a w < c.c0 → c.c0 < b w → w ∈ p.s.vis

/-- the state after pulling `v` under the graph frame `u` (before `v` is entered) -/
@[expose] def pull (p : PState W) (u v : W) : PState W :=
  ⟨{ p.s with chi := max p.s.chi (p.s.post v), gs := v :: p.s.gs }, setPar p.par v u⟩

theorem childStep_pull (c : Cfg W) (rec : W → PState W → PState W) (u v : W) (p : PState W)
    (h : (overlap c p.s v && !subsetCi c p.s v && decide (v ∉ p.s.vis)) = true) :
    childStep c rec true u v p = rec v (pull p u v) := by
  unfold childStep
  simp only [ite_true]
  rw [if_pos h]
  rfl

theorem childStep_skip (c : Cfg W) (rec : W → PState W → PState W) (u v : W) (p : PState W)
    (h : ¬ (overlap c p.s v && !subsetCi c p.s v && decide (v ∉ p.s.vis)) = true) :
    childStep c rec true u v p = p := by
  unfold childStep
  simp only [ite_true]
  rw [if_neg h]

theorem pull_good (c : Cfg W) (p : PState W) (u v : W) (h : Good c.c0 p) : Good c.c0 (pull p u v) := by
  obtain ⟨⟨a, b, c', d, e⟩, f⟩ := h
  exact ⟨⟨a, b, c', d, e⟩, f⟩

theorem pull_rel (c : Cfg W) (p : PState W) (u v : W) (h : Good c.c0 p) :
    Rel c.c0 p (pull p u v) :=
  ⟨pull_good c p u v h, fun _ m => m, fun _ m => m, fun _ _ n => absurd ‹_› n,
    Nat.le_max_left _ _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem visit_env (c : Cfg W) (a b : W → Nat) (par0 : W → Option W)
    (hroot : ∀ v, v ∈ c.gsucc c.root) (n : Nat) (u : W) (p : PState W) (h : Env c a b par0 p)
    (hu : u ∉ p.s.vis) : Env c a b par0 (visit c n u p) := by
  have r := visit_rel c n u p h.good hu
  refine ⟨r.1, ?_, Nat.le_trans h.chilo r.2.2.2.2.1, visit_pi c par0 n u p h.pi,
    visit_te c hroot n u p h.te, visit_pi2 c par0 n u p h.pi2⟩
  intro v nv
  have nv' : v ∉ p.s.vis := fun m => nv (visit_vis_mono c n u p v m)
  have fr := frame_unvisited c.c0 p _ r v nv
  rw [fr.1, fr.2]
  exact h.stamps v nv'

theorem pull_env (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (p : PState W) (u v : W)
    (h : Env c a b par0 p) (hu : u ∈ p.s.vis) (hv : v ∈ c.gsucc u) (hvv : v ∉ p.s.vis)
    (hpost : p.s.post v = b v) :
    Env c a b par0 (pull p u v) := by
  refine ⟨pull_good c p u v h.good, h.stamps, ?_, ?_, ?_, ?_⟩
  · show b c.t ≤ max p.s.chi (p.s.post v)
    exact Nat.le_trans h.chilo (Nat.le_max_left _ _)
  · intro x w m nw
    replace m : setPar p.par v u x = some w := m
    unfold setPar at m
    by_cases e : x = v
    · simp only [e, ite_true, Option.some.injEq] at m
      subst m; exact absurd hu nw
    · simp only [e, ite_false] at m
      exact h.pi x w m nw
  · intro x w m
    replace m : setPar p.par v u x = some w := m
    unfold setPar at m
    by_cases e : x = v
    · simp only [e, ite_true, Option.some.injEq] at m
      subst e; subst m; exact hv
    · simp only [e, ite_false] at m
      exact h.te x w m
  · intro x w m nw nx ng
    have ng' : x ∉ p.s.gs := fun mm => ng (List.mem_cons_of_mem _ mm)
    have hxv : x ≠ v := fun e => ng (e ▸ List.mem_cons_self)
    show setPar p.par v u x = some w
    unfold setPar
    simp only [hxv, ite_false]
    exact h.pi2 x w m nw nx ng'


/-! ## Graph-frame coverage -/

/-- environment + chain visited + the window stays inside `T(r)` -/
@[expose] def GH (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x r : W) (q : PState W) : Prop :=
  Env c a b par0 q ∧ AV c a b x r q ∧ q.s.chi < b r

/-- `v` is visited, entirely before the window, or a strict super-interval of `T(r)` -/
@[expose] def Covd (c : Cfg W) (a b : W → Nat) (r : W) (q : PState W) (v : W) : Prop :=
  v ∈ q.s.vis ∨ b v < c.c0 ∨ (a v < a r ∧ b r < b v)

theorem covd_mono (c : Cfg W) (a b : W → Nat) (r : W) (q q' : PState W) (v : W)
    (h : ∀ z ∈ q.s.vis, z ∈ q'.s.vis) (hv : Covd c a b r q v) : Covd c a b r q' v := by
  rcases hv with m | m
  · exact Or.inl (h v m)
  · exact Or.inr m

theorem av_mono (c : Cfg W) (a b : W → Nat) (x r : W) (q q' : PState W)
    (h : ∀ z ∈ q.s.vis, z ∈ q'.s.vis) (hv : AV c a b x r q) : AV c a b x r q' :=
  ⟨h _ hv.1, fun w h1 h2 h3 => h _ (hv.2 w h1 h2 h3)⟩

/-- all graph successors of `w` are covered -/
@[expose] def CovAll (c : Cfg W) (a b : W → Nat) (r : W) (q : PState W) (w : W) : Prop :=
  ∀ v ∈ c.gsucc w, Covd c a b r q v

/-- frame-entry invariant of a graph-frame loop (`gs0`: the `gs` at frame entry) -/
def FI (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r u : W) (n : Nat)
    (gs0 vis0 : List W) (q : PState W) : Prop :=
  GH c a b par0 x r q ∧ y ∈ q.s.vis ∧ u ∈ q.s.vis ∧ b u ≤ q.s.chi ∧ cnt c q ≤ n ∧
    (∀ g ∈ q.s.gs, g ∈ q.s.vis) ∧ (∀ w ∈ q.s.gs, w ∈ gs0 ∨ CovAll c a b r q w) ∧
    (∀ g ∈ gs0, g ∈ q.s.gs) ∧ (∀ z ∈ q.s.vis, z ∈ vis0 ∨ z ∈ q.s.gs) ∧
    (∀ z ∈ q.s.vis, z ∈ vis0 ∨ z = u ∨ (z, true) ∈ q.s.log) ∧ q.s.post u = b u ∧
    (u, true) ∉ q.s.log

theorem step_graph (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), GH c a b par0 x r q → y ∈ q.s.vis → w ∉ q.s.vis →
      w ∈ q.s.gs → b w ≤ q.s.chi → cnt c q ≤ n → (∀ g ∈ q.s.gs, g ∈ q.s.vis ∨ g = w) →
      (visit c n w q).s.chi < b r ∧ y ∈ (visit c n w q).s.vis ∧ w ∈ (visit c n w q).s.vis ∧
      (∀ v ∈ c.gsucc w, Covd c a b r (visit c n w q) v) ∧
      (∀ g ∈ (visit c n w q).s.gs, g ∈ (visit c n w q).s.vis) ∧
      (∀ g ∈ (visit c n w q).s.gs, g ∈ q.s.gs ∨ CovAll c a b r (visit c n w q) g) ∧
      (∀ g ∈ q.s.gs, g ∈ (visit c n w q).s.gs) ∧
      (∀ z ∈ (visit c n w q).s.vis, z ∉ q.s.vis → z ∈ (visit c n w q).s.gs) ∧
      (∀ z ∈ (visit c n w q).s.vis, z ∉ q.s.vis → (z, true) ∈ (visit c n w q).s.log))
    (u v : W) (hv : v ∈ c.gsucc u) (gs0 vis0 : List W) (acc : PState W)
    (h : FI c a b par0 x y r u n gs0 vis0 acc) :
    FI c a b par0 x y r u n gs0 vis0 (childStep c (visit c n) true u v acc) ∧
      (∀ z ∈ acc.s.vis, z ∈ (childStep c (visit c n) true u v acc).s.vis) ∧
      Covd c a b r (childStep c (visit c n) true u v acc) v := by
  obtain ⟨⟨E, A, hchi⟩, hy, hu, hbu, hcnt, hgsv, hcv, hgm, hnw, hfin, hpost, hnl⟩ := h
  have O := C.old
  by_cases hc : (overlap c acc.s v && !subsetCi c acc.s v && decide (v ∉ acc.s.vis)) = true
  · rw [childStep_pull c (visit c n) u v acc hc]
    simp only [overlap, subsetCi, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      decide_eq_false_iff_not] at hc
    obtain ⟨⟨ov, nsub⟩, hvv⟩ := hc
    have hvv' : v ∉ acc.s.vis := hvv
    have st := E.stamps v hvv'
    rw [st.1, st.2] at ov nsub
    have hvx : v ≠ x := fun e => hvv' (e ▸ A.1)
    have hav : a r ≤ a v → a v < c.c0 → c.c0 < b v → False :=
      fun h1 h2 h3 => hvv' (A.2 v h1 h2 h3)
    have wg := window_geom O acc.s.chi hchi v hav hvx ov.1 ov.2 (by
      intro hh
      have e : (decide (a v ≤ c.c0) && decide (acc.s.chi ≤ b v)) = true := by simp [hh.1, hh.2]
      rw [e] at nsub
      exact Bool.noConfusion nsub)
    have Ep := pull_env c a b par0 acc u v E hu hv hvv' st.2
    have pch : (pull acc u v).s.chi = max acc.s.chi (b v) := by
      show max acc.s.chi (acc.s.post v) = _
      rw [st.2]
    have GHp : GH c a b par0 x r (pull acc u v) :=
      ⟨Ep, A, by rw [pch]; omega⟩
    have bvc : b v ≤ (pull acc u v).s.chi := by rw [pch]; omega
    have hcp : cnt c (pull acc u v) ≤ n := hcnt
    have hgp : ∀ g ∈ (pull acc u v).s.gs, g ∈ (pull acc u v).s.vis ∨ g = v := by
      intro g m
      rcases List.mem_cons.mp m with e | m'
      · exact Or.inr e
      · exact Or.inl (hgsv g m')
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9⟩ := ih v (pull acc u v) GHp hy hvv' (List.mem_cons_self) bvc hcp hgp
    have vm := visit_vis_mono c n v (pull acc u v)
    have vr := visit_rel c n v (pull acc u v) Ep.good hvv'
    have grow : ∀ z ∈ acc.s.vis, z ∈ (visit c n v (pull acc u v)).s.vis := vm
    have Eq' := visit_env c a b par0 C.hroot n v (pull acc u v) Ep hvv'
    refine ⟨⟨⟨Eq', av_mono c a b x r _ _ grow A, i1⟩, i2, grow u hu, ?_, ?_, i5, ?_, ?_, ?_, ?_, ?_, ?_⟩, grow, Or.inl i3⟩
    · have := vr.2.2.2.2.1
      rw [pch] at this
      omega
    · exact Nat.le_trans (cnt_mono c _ _ grow) hcnt
    · intro w m
      by_cases hw : w ∈ (pull acc u v).s.gs
      · rcases List.mem_cons.mp hw with e | e
        · exact Or.inr (by rw [e]; exact i4)
        · rcases hcv w e with e' | e'
          · exact Or.inl e'
          · exact Or.inr (fun z mz => covd_mono c a b r _ _ z grow (e' z mz))
      · rcases i6 w m with e | e
        · exact absurd e hw
        · exact Or.inr e
    · intro g m
      exact i7 g (List.mem_cons_of_mem _ (hgm g m))
    · intro z m
      by_cases hz : z ∈ acc.s.vis
      · rcases hnw z hz with e | e
        · exact Or.inl e
        · exact Or.inr (i7 z (List.mem_cons_of_mem _ e))
      · exact Or.inr (i8 z m hz)
    · intro z m
      by_cases hz : z ∈ acc.s.vis
      · rcases hfin z hz with e | e | e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
        · exact Or.inr (Or.inr (vr.2.2.1 _ e))
      · exact Or.inr (Or.inr (i9 z m hz))
    · have := vr.2.2.2.2.2.2 u (fun mm => by
        by_cases m' : (u, true) ∈ (pull acc u v).s.log
        · exact m'
        · exact absurd hu (vr.2.2.2.1 _ mm m'))
      rw [this]; exact hpost
    · intro mm
      by_cases m' : (u, true) ∈ (pull acc u v).s.log
      · exact hnl m'
      · exact absurd hu (vr.2.2.2.1 _ mm m')
  · rw [childStep_skip c (visit c n) u v acc hc]
    refine ⟨⟨⟨E, A, hchi⟩, hy, hu, hbu, hcnt, hgsv, hcv, hgm, hnw, hfin, hpost, hnl⟩, fun z m => m, ?_⟩
    by_cases hvv : v ∈ acc.s.vis
    · exact Or.inl hvv
    · right
      have st := E.stamps v hvv
      have hcl : (overlap c acc.s v && !subsetCi c acc.s v && decide (v ∉ acc.s.vis)) = false := by
        cases e : (overlap c acc.s v && !subsetCi c acc.s v && decide (v ∉ acc.s.vis))
        · rfl
        · exact absurd e hc
      simp only [overlap, subsetCi, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not,
        decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcl
      rw [st.1, st.2] at hcl
      have ytop := E.chilo
      rw [C.t_eq] at ytop
      have c0chi : c.c0 < acc.s.chi := by
        have := O.fwd; have := O.ab y; have := O.c0eq; omega
      have hav : a r ≤ a v → a v < c.c0 → c.c0 < b v → False :=
        fun h1 h2 h3 => hvv (A.2 v h1 h2 h3)
      have nf : ¬ b u < a v := by
        rcases C.nofwd u v hv with ⟨_, e⟩ | e
        · subst e; exact absurd hy (fun m => hvv m)
        · exact e
      apply skip_geom O acc.s.chi c0chi hchi u v hav hbu nf
      rcases hcl with (h1 | h1) | h1
      · left; intro hh; rcases h1 with h | h
        · exact h hh.1
        · exact h hh.2
      · right; exact h1
      · exact absurd (Classical.not_not.mp h1) hvv

theorem fold_graph (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (n : Nat)
    (ih : ∀ (w : W) (q : PState W), GH c a b par0 x r q → y ∈ q.s.vis → w ∉ q.s.vis →
      w ∈ q.s.gs → b w ≤ q.s.chi → cnt c q ≤ n → (∀ g ∈ q.s.gs, g ∈ q.s.vis ∨ g = w) →
      (visit c n w q).s.chi < b r ∧ y ∈ (visit c n w q).s.vis ∧ w ∈ (visit c n w q).s.vis ∧
      (∀ v ∈ c.gsucc w, Covd c a b r (visit c n w q) v) ∧
      (∀ g ∈ (visit c n w q).s.gs, g ∈ (visit c n w q).s.vis) ∧
      (∀ g ∈ (visit c n w q).s.gs, g ∈ q.s.gs ∨ CovAll c a b r (visit c n w q) g) ∧
      (∀ g ∈ q.s.gs, g ∈ (visit c n w q).s.gs) ∧
      (∀ z ∈ (visit c n w q).s.vis, z ∉ q.s.vis → z ∈ (visit c n w q).s.gs) ∧
      (∀ z ∈ (visit c n w q).s.vis, z ∉ q.s.vis → (z, true) ∈ (visit c n w q).s.log))
    (u : W) (gs0 vis0 : List W) (kids : List W) (hk : ∀ v ∈ kids, v ∈ c.gsucc u) :
    ∀ acc : PState W, FI c a b par0 x y r u n gs0 vis0 acc →
      FI c a b par0 x y r u n gs0 vis0 (kids.foldl (fun q v => childStep c (visit c n) true u v q) acc) ∧
      (∀ z ∈ acc.s.vis, z ∈ (kids.foldl (fun q v => childStep c (visit c n) true u v q) acc).s.vis) ∧
      ∀ v ∈ kids, Covd c a b r (kids.foldl (fun q v => childStep c (visit c n) true u v q) acc) v := by
  induction kids with
  | nil => intro acc h; exact ⟨h, fun _ m => m, fun v m => absurd m (List.not_mem_nil)⟩
  | cons v rest ihk =>
    intro acc h
    simp only [List.foldl_cons]
    obtain ⟨h1, g1, cv1⟩ := step_graph c a b par0 x y r C n ih u v (hk v List.mem_cons_self) gs0 vis0 acc h
    obtain ⟨h2, g2, cv2⟩ := ihk (fun w m => hk w (List.mem_cons_of_mem _ m)) _ h1
    refine ⟨h2, fun z m => g2 z (g1 z m), ?_⟩
    intro w m
    rcases List.mem_cons.mp m with e | m'
    · subst e; exact covd_mono c a b r _ _ _ g2 cv1
    · exact cv2 w m'

theorem env_enter_clear (c : Cfg W) (a b : W → Nat) (par0 : W → Option W)
    (hroot : ∀ v, v ∈ c.gsucc c.root) (u : W) (p : PState W) (E : Env c a b par0 p)
    (hu : u ∉ p.s.vis) :
    Env c a b par0 ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ := by
  have er := enter_rel c p u E.good hu
  refine ⟨⟨er.1.1, er.1.2⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro v nv
    have nv' : v ∉ p.s.vis := fun m => nv (enterStep_vis c.t u p.s v m)
    have fr := frame_unvisited c.c0 p _ er v nv
    exact ⟨fr.1.trans (E.stamps v nv').1, fr.2.trans (E.stamps v nv').2⟩
  · show b c.t ≤ (enterStep c.t u p.s).chi
    rw [enterStep_chi]; exact E.chilo
  · intro v w m nw
    replace m : clearKids c.root p.par u v = some w := m
    unfold clearKids at m
    by_cases e : p.par v = some u
    · simp only [e, ite_true, Option.some.injEq] at m
      exact Or.inl m.symm
    · simp only [e, ite_false] at m
      exact E.pi v w m (fun mm => nw (enterStep_vis c.t u p.s w mm))
  · exact te_clear c hroot ⟨enterStep c.t u p.s, p.par⟩ u (fun v w m => E.te v w m)
  · intro v w m nw nv ng
    have hwu : w ≠ u := fun e => nw (e ▸ enterStep_visited c.t u p.s)
    have ng' : v ∉ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact ng
    have := E.pi2 v w m (fun mm => nw (enterStep_vis c.t u p.s w mm))
      (fun mm => nv (enterStep_vis c.t u p.s v mm)) ng'
    show clearKids c.root p.par u v = some w
    unfold clearKids
    have hne : ¬ p.par v = some u := by
      intro e; rw [this] at e; exact hwu (Option.some.inj e)
    simp only [hne, ite_false]
    exact this

theorem visit_graph (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) : ∀ (n : Nat) (u : W) (p : PState W),
    GH c a b par0 x r p → (y ∈ p.s.vis ∨ u = y) → u ∉ p.s.vis → u ∈ p.s.gs →
    b u ≤ p.s.chi → cnt c p ≤ n → (∀ g ∈ p.s.gs, g ∈ p.s.vis ∨ g = u) →
    (visit c n u p).s.chi < b r ∧ y ∈ (visit c n u p).s.vis ∧ u ∈ (visit c n u p).s.vis ∧
      (∀ v ∈ c.gsucc u, Covd c a b r (visit c n u p) v) ∧
      (∀ g ∈ (visit c n u p).s.gs, g ∈ (visit c n u p).s.vis) ∧
      (∀ g ∈ (visit c n u p).s.gs, g ∈ p.s.gs ∨ CovAll c a b r (visit c n u p) g) ∧
      (∀ g ∈ p.s.gs, g ∈ (visit c n u p).s.gs) ∧
      (∀ z ∈ (visit c n u p).s.vis, z ∉ p.s.vis → z ∈ (visit c n u p).s.gs) ∧
      (∀ z ∈ (visit c n u p).s.vis, z ∉ p.s.vis → (z, true) ∈ (visit c n u p).s.log) := by
  intro n
  induction n with
  | zero =>
    intro u p _ _ hnv _ _ hc _
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, C.hvs u, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro u p hgh hy hnv hgs hbu hc hgp
    obtain ⟨E, A, hchi⟩ := hgh
    have er := enter_rel c p u E.good hnv
    have E2 := env_enter_clear c a b par0 C.hroot u p E hnv
    have hg : decide (u ∈ (enterStep c.t u p.s).gs) = true := by
      simp [enterStep_gs, hgs]
    have grow : ∀ z ∈ p.s.vis, z ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s
    have c1 : cnt c ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ < cnt c p :=
      cnt_lt c p _ u (C.hvs u) hnv grow (enterStep_visited c.t u p.s)
    have F := fold_graph c a b par0 x y r C n
      (fun w q hq hyq hw hgq hb hcq hgg => ih w q hq (Or.inl hyq) hw hgq hb hcq hgg) u p.s.gs p.s.vis (c.gsucc u)
      (fun v m => m) ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩
      ⟨⟨E2, av_mono c a b x r p _ grow A, by
          show (enterStep c.t u p.s).chi < b r
          rw [enterStep_chi]; exact hchi⟩,
        (by rcases hy with m | e
            · exact grow y m
            · subst e; exact enterStep_visited c.t u p.s),
        enterStep_visited c.t u p.s,
        (by show b u ≤ (enterStep c.t u p.s).chi
            rw [enterStep_chi]; exact hbu),
        by omega,
        (by intro g m
            rw [show (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W).s.gs = p.s.gs
              from enterStep_gs c.t u p.s] at m
            rcases hgp g m with e | e
            · exact grow g e
            · rw [e]; exact enterStep_visited c.t u p.s),
        (by intro w m
            rw [show (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W).s.gs = p.s.gs
              from enterStep_gs c.t u p.s] at m
            exact Or.inl m),
        (by intro g m
            rw [show (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W).s.gs = p.s.gs
              from enterStep_gs c.t u p.s]
            exact m),
        (by intro z m
            rcases enterStep_vis_sub c.t u p.s z m with e | e
            · right
              rw [show (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W).s.gs = p.s.gs
                from enterStep_gs c.t u p.s, e]
              exact hgs
            · exact Or.inl e),
        (by intro z m
            rcases enterStep_vis_sub c.t u p.s z m with e | e
            · exact Or.inr (Or.inl e)
            · exact Or.inl e),
        (by show (enterStep c.t u p.s).post u = b u
            rw [enterStep_post]; exact (E.stamps u hnv).2),
        (by intro m
            rcases enterStep_log c.t u p.s _ m with m | m
            · exact hnv (E.good.2 u m)
            · simp at m)⟩
    obtain ⟨⟨⟨_, _, f1⟩, f2, f3, hb9, _, f5, f6, f7, f8, f9, f10, f11⟩, _, f4⟩ := F
    simp only [visit, enterStep_gs, hgs, decide_true, ite_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (exitStep u _).chi < b r
      rw [exitStep_chi]; exact f1
    · show y ∈ (exitStep u _).vis
      rw [exitStep_vis]; exact f2
    · show u ∈ (exitStep u _).vis
      rw [exitStep_vis]; exact f3
    · intro v m
      have := f4 v m
      unfold Covd at this ⊢
      rw [show ((exitStep u _).vis) = _ from exitStep_vis _ _] 
      exact this
    · intro g m
      show g ∈ (exitStep u _).vis
      rw [exitStep_vis]
      apply f5
      rw [exitStep_gs] at m
      exact m
    · intro g m
      rw [exitStep_gs] at m
      rcases f6 g m with e | e
      · exact Or.inl e
      · exact Or.inr (fun v mv => by
          have := e v mv
          unfold Covd at this ⊢
          rw [show ((exitStep u _).vis) = _ from exitStep_vis _ _]
          exact this)
    · intro g m
      show g ∈ (exitStep u _).gs
      rw [exitStep_gs]
      exact f7 g m
    · intro z m hz
      show z ∈ (exitStep u _).gs
      rw [exitStep_gs]
      have m' : z ∈ (exitStep u _).vis := m
      rw [exitStep_vis] at m'
      rcases f8 z m' with e | e
      · exact absurd e hz
      · exact e
    · intro z m hz
      show (z, true) ∈ (exitStep u _).log
      have m' : z ∈ (exitStep u _).vis := m
      rw [exitStep_vis] at m'
      rcases f9 z m' with e | e | e
      · exact absurd e hz
      · rw [e]
        have hc : (List.foldl (fun q v => childStep c (visit c n) true u v q)
            (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) (c.gsucc u)).s.post u ≤
            (List.foldl (fun q v => childStep c (visit c n) true u v q)
            (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) (c.gsucc u)).s.chi := by
          rw [f10]; exact hb9
        unfold exitStep
        rw [if_pos hc]
        simp
      · exact exitStep_log_sup u _ _ e

/-- old children of a graph frame inside the window are all visited when the frame finishes -/
theorem visit_graph_children (c : Cfg W) (a b : W → Nat) (par0 : W → Option W) (x y r : W)
    (C : Ctx c a b par0 x y r) (n : Nat) (u : W) (p : PState W)
    (hgh : GH c a b par0 x r p) (hy : y ∈ p.s.vis ∨ u = y) (hnv : u ∉ p.s.vis)
    (hgs : u ∈ p.s.gs) (hbu : b u ≤ p.s.chi) (hc : cnt c p ≤ n)
    (hgp : ∀ g ∈ p.s.gs, g ∈ p.s.vis ∨ g = u)
    (g1 : c.c0 < a u) (g2 : a r < a u) (g3 : b u < b r) :
    ∀ v, par0 v = some u → v ∈ (visit c n u p).s.vis := by
  intro v hv
  obtain ⟨_, _, _, cov, _, _, _, _⟩ := visit_graph c a b par0 x y r C n u p hgh hy hnv hgs hbu hc hgp
  have O := C.old
  rcases cov v (C.te0 v u hv) with m | m | m
  · exact m
  · exfalso
    by_cases e : v = y
    · subst e
      rw [C.ypar] at hv
      have eu : x = u := Option.some.inj hv
      subst eu
      have := O.c0eq; have := O.ab x; omega
    · have := O.nest v u hv e
      have := O.ab v
      omega
  · exfalso
    by_cases e : v = y
    · subst e
      rw [C.ypar] at hv
      have eu : x = u := Option.some.inj hv
      subst eu
      have := O.c0eq; have := O.ab x; have := O.rx; omega
    · have := O.nest v u hv e
      omega

end LNF.Reducible.DfsIns
