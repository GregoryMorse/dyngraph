module

public import LNF.Reducible.DfsInsertionGP

public section

/-! Dispatch adequacy of the adopting-insertion traversal (paper `lem:reexec` (E2)): the graph search
    runs *exactly* at the current-tree descendants of the target `y = c.t`.

    The pure model `visit` decides a vertex's frame kind by membership in the list `gs` of
    graph-search vertices (`t` and every vertex re-hung by a graph search).  The routine decides it by
    the ancestor test `isAncestor(u, t)` in the *current* tree `par`.  Part 1: the invariant `AdInv`
    (every visited graph-search vertex is a current-tree descendant of `t`; no visited non-graph-search
    vertex is; visited vertices other than `t` have visited parents) and its preservation by the entry
    step, the clearing of a graph frame's children and a pull. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {W : Type u} [DecidableEq W]

/-- chains of visited vertices survive a parent map that agrees on them -/
theorem chain_transfer {par par' : W → Option W} {V : W → Prop} {a : W} {b : W}
    (h : Anc0 par a b) :
    (∀ v, V v → v ≠ a → ∀ w, par v = some w → V w) →
    (∀ v, V v → v ≠ a → par' v = par v) → V b → Anc0 par' a b := by
  induction h with
  | refl => intro _ _ _; exact Anc0.refl _
  | @step m b' h' hb ih =>
    intro hA3 hag hV
    by_cases e : b' = a
    · rw [e]; exact Anc0.refl a
    · exact Anc0.step (ih hA3 hag (hA3 b' hV e m hb)) (by rw [hag b' hV e]; exact hb)

/-- the invariant relating graph-search membership to current-tree ancestry of `t` -/
def AdInv (c : Cfg W) (q : PState W) : Prop :=
  c.t ∈ q.s.gs ∧ GP c q ∧
  (∀ v ∈ q.s.gs, v ∈ q.s.vis → Anc0 q.par c.t v) ∧
  (∀ v ∈ q.s.vis, v ∉ q.s.gs → ¬ Anc0 q.par c.t v) ∧
  (∀ v ∈ q.s.vis, v ≠ c.t → ∀ w, q.par v = some w → w ∈ q.s.vis)

/-- what a call on `u` is entered with: `u` is the target, the root, or hangs under a visited vertex
that is not a graph-search vertex unless `u` is one -/
def AdCtx (c : Cfg W) (u : W) (q : PState W) : Prop :=
  u = c.t ∨ (u = c.root ∧ q.par u = none) ∨
    ∃ f, q.par u = some f ∧ f ∈ q.s.vis ∧ (u ∈ q.s.gs ∨ f ∉ q.s.gs)

theorem adinv_anc_of_gs (c : Cfg W) (q : PState W) (h : AdInv c q) (u : W) (hu : u ∈ q.s.gs) :
    Anc0 q.par c.t u := by
  obtain ⟨_, hgp, hA1, _, _⟩ := h
  by_cases e : u = c.t
  · rw [e]; exact Anc0.refl _
  · rcases hgp u hu with h1 | ⟨w, hw, hwg, hwv⟩
    · exact absurd h1 e
    · exact Anc0.step (hA1 w hwg hwv) hw

theorem adinv_not_anc (c : Cfg W) (q : PState W) (h : AdInv c q) (u : W) (hc : AdCtx c u q)
    (hu : u ∉ q.s.gs) : ¬ Anc0 q.par c.t u := by
  obtain ⟨h0, _, _, hA2, _⟩ := h
  intro a
  rcases hc with e | ⟨_, hn⟩ | ⟨f, hf, hfv, hfg⟩
  · exact hu (e ▸ h0)
  · cases a with
    | refl => exact hu h0
    | step _ hb => rw [hn] at hb; cases hb
  · have nfg : f ∉ q.s.gs := hfg.elim (fun m => absurd m hu) id
    cases a with
    | refl => exact hu h0
    | step h' hb =>
      rw [hf] at hb
      have := Option.some.inj hb
      subst this
      exact hA2 _ hfv nfg h'

/-- **The entry test.**  At the entry of `u`, membership in `gs` is exactly current-tree descent
from `t`. -/
theorem adinv_test (c : Cfg W) (q : PState W) (h : AdInv c q) (u : W) (hc : AdCtx c u q) :
    u ∈ q.s.gs ↔ Anc0 q.par c.t u :=
  ⟨adinv_anc_of_gs c q h u, fun a => Classical.byContradiction fun n => adinv_not_anc c q h u hc n a⟩

theorem gp_enter (c : Cfg W) (u : W) (p : PState W) (h : GP c p) :
    GP c (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
  intro v m
  have m' : v ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
  rcases h v m' with h1 | ⟨w, hw, hg, hv⟩
  · exact Or.inl h1
  · exact Or.inr ⟨w, hw, by show w ∈ (enterStep c.t u p.s).gs; rw [enterStep_gs]; exact hg,
      enterStep_vis c.t u p.s w hv⟩

theorem gp_clear (c : Cfg W) (u : W) (p : PState W) (h : GP c p) (hu : u ∉ p.s.vis) :
    GP c (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
  intro v m
  have m' : v ∈ p.s.gs := by rw [← enterStep_gs c.t u p.s]; exact m
  rcases h v m' with h1 | ⟨w, hw, hg, hv⟩
  · exact Or.inl h1
  · right
    have hne : p.par v ≠ some u := by
      rw [hw]; intro e
      have := Option.some.inj e
      exact hu (by rw [← this]; exact hv)
    refine ⟨w, ?_, by show w ∈ (enterStep c.t u p.s).gs; rw [enterStep_gs]; exact hg,
      enterStep_vis c.t u p.s w hv⟩
    show clearKids c.root p.par u v = some w
    unfold clearKids
    rw [ite_eq_right hne]; exact hw

/-- entry of `u` -/
theorem adinv_enter (c : Cfg W) (u : W) (p : PState W) (h : AdInv c p) (hc : AdCtx c u p) :
    AdInv c (⟨enterStep c.t u p.s, p.par⟩ : PState W) := by
  have hh := h
  obtain ⟨h0, hgp, hA1, hA2, hA3⟩ := h
  have gsE : (enterStep c.t u p.s).gs = p.s.gs := enterStep_gs c.t u p.s
  refine ⟨by show c.t ∈ (enterStep c.t u p.s).gs; rw [gsE]; exact h0, gp_enter c u p hgp, ?_, ?_, ?_⟩
  · intro v m hv
    have m' : v ∈ p.s.gs := by rw [← gsE]; exact m
    rcases enterStep_vis_sub c.t u p.s v hv with e | e
    · rw [e] at m' ⊢; exact adinv_anc_of_gs c p hh u m'
    · exact hA1 v m' e
  · intro v hv nm
    have nm' : v ∉ p.s.gs := fun m => nm (by show v ∈ (enterStep c.t u p.s).gs; rw [gsE]; exact m)
    rcases enterStep_vis_sub c.t u p.s v hv with e | e
    · rw [e] at nm' ⊢; exact adinv_not_anc c p hh u hc nm'
    · exact hA2 v e nm'
  · intro v hv ne w hw
    rcases enterStep_vis_sub c.t u p.s v hv with e | e
    · rw [e] at hw ne
      rcases hc with e2 | ⟨_, hn⟩ | ⟨f, hf, hfv, _⟩
      · exact absurd e2 ne
      · have : p.par u = some w := hw
        rw [hn] at this; cases this
      · have : p.par u = some w := hw
        rw [hf] at this
        have := Option.some.inj this
        subst this
        exact enterStep_vis c.t u p.s _ hfv
    · exact enterStep_vis c.t u p.s w (hA3 v e ne w hw)

/-- clearing the children of the entered graph-search vertex `u` -/
theorem adinv_clear (c : Cfg W) (u : W) (p : PState W) (h : AdInv c p) (hu : u ∉ p.s.vis)
    (hug : u ∈ p.s.gs) :
    AdInv c (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := by
  have hh := h
  obtain ⟨h0, hgp, hA1, hA2, hA3⟩ := h
  have gsE : (enterStep c.t u p.s).gs = p.s.gs := enterStep_gs c.t u p.s
  have hag : ∀ v, v ∈ p.s.vis → v ≠ c.t → clearKids c.root p.par u v = p.par v := by
    intro v hv ne
    unfold clearKids
    have : p.par v ≠ some u := by
      intro e
      exact hu (hA3 v hv ne u e)
    rw [if_neg this]
  have hA3' : ∀ v, v ∈ p.s.vis → v ≠ c.t → ∀ w, p.par v = some w → w ∈ p.s.vis :=
    fun v hv ne w hw => hA3 v hv ne w hw
  have hA3'' : ∀ v, v ∈ p.s.vis → v ≠ c.t → ∀ w, clearKids c.root p.par u v = some w →
      w ∈ p.s.vis := by
    intro v hv ne w hw
    rw [hag v hv ne] at hw
    exact hA3 v hv ne w hw
  refine ⟨by show c.t ∈ (enterStep c.t u p.s).gs; rw [gsE]; exact h0, gp_clear c u p hgp hu, ?_, ?_, ?_⟩
  · intro v m hv
    have m' : v ∈ p.s.gs := by rw [← gsE]; exact m
    rcases enterStep_vis_sub c.t u p.s v hv with e | e
    · rw [e] at m' ⊢
      by_cases et : u = c.t
      · rw [et]; exact Anc0.refl _
      · rcases hgp u m' with h1 | ⟨w, hw, hwg, hwv⟩
        · exact absurd h1 et
        · have anw := chain_transfer (V := fun x => x ∈ p.s.vis) (par' := clearKids c.root p.par u)
            (hA1 w hwg hwv) hA3' hag hwv
          have : clearKids c.root p.par u u = some w := by
            unfold clearKids
            have : p.par u ≠ some u := by
              rw [hw]; intro e2
              have := Option.some.inj e2
              exact hu (by rw [← this]; exact hwv)
            rw [if_neg this]; exact hw
          exact Anc0.step anw this
    · exact chain_transfer (V := fun x => x ∈ p.s.vis) (par' := clearKids c.root p.par u)
        (hA1 v m' e) hA3' hag e
  · intro v hv nm
    have nm' : v ∉ p.s.gs := fun m => nm (by show v ∈ (enterStep c.t u p.s).gs; rw [gsE]; exact m)
    rcases enterStep_vis_sub c.t u p.s v hv with e | e
    · exact absurd (by rw [e]; exact hug) nm'
    · intro a
      exact hA2 v e nm' (chain_transfer (V := fun x => x ∈ p.s.vis) (par := clearKids c.root p.par u)
        (par' := p.par) a hA3'' (fun x hx ne => (hag x hx ne).symm) e)
  · intro v hv ne w hw
    rcases enterStep_vis_sub c.t u p.s v hv with e | e
    · rw [e] at hw ne
      rcases hgp u hug with h1 | ⟨w', hw', hwg, hwv⟩
      · exact absurd h1 ne
      · have hne : p.par u ≠ some u := by
          rw [hw']; intro e2
          have := Option.some.inj e2
          exact hu (by rw [← this]; exact hwv)
        have hw2 : clearKids c.root p.par u u = some w := hw
        unfold clearKids at hw2
        rw [if_neg hne, hw'] at hw2
        have := Option.some.inj hw2
        rw [← this]
        exact enterStep_vis c.t u p.s _ hwv
    · exact enterStep_vis c.t u p.s w (hA3'' v e ne w hw)

/-- a pull under the graph frame `u` -/
theorem adinv_pull (c : Cfg W) (p : PState W) (u v : W) (h : AdInv c p)
    (hu : u ∈ p.s.gs ∧ u ∈ p.s.vis) (hv : v ∉ p.s.vis) : AdInv c (pull p u v) := by
  obtain ⟨h0, hgp, hA1, hA2, hA3⟩ := h
  have hag : ∀ x, x ∈ p.s.vis → x ≠ c.t → setPar p.par v u x = p.par x := by
    intro x hx _
    have : x ≠ v := fun e => hv (by rw [← e]; exact hx)
    simp [setPar, this]
  have hA3' : ∀ x, x ∈ p.s.vis → x ≠ c.t → ∀ w, setPar p.par v u x = some w → w ∈ p.s.vis := by
    intro x hx ne w hw
    rw [hag x hx ne] at hw
    exact hA3 x hx ne w hw
  refine ⟨List.mem_cons_of_mem _ h0, gp_pull c p u v hu hgp, ?_, ?_, ?_⟩
  · intro x m hx
    have m' : x ∈ v :: p.s.gs := m
    have mg : x ∈ p.s.gs := by
      rcases List.mem_cons.mp m' with e | e
      · exact absurd (by rw [← e]; exact hx) hv
      · exact e
    exact chain_transfer (V := fun y => y ∈ p.s.vis) (par' := setPar p.par v u)
      (hA1 x mg hx) hA3 hag hx
  · intro x hx nm
    have nm' : x ∉ p.s.gs := fun m => nm (List.mem_cons_of_mem _ m)
    intro a
    exact hA2 x hx nm' (chain_transfer (V := fun y => y ∈ p.s.vis) (par := setPar p.par v u)
      (par' := p.par) a hA3' (fun y hy ne => (hag y hy ne).symm) hx)
  · intro x hx ne w hw
    exact hA3 x hx ne w (by rw [← hag x hx ne]; exact hw)

/-- graph-search membership only gains vertices that were unvisited -/
def PGs (p q : PState W) : Prop :=
  (∀ x ∈ p.s.vis, x ∈ q.s.vis) ∧ ∀ g ∈ q.s.gs, g ∈ p.s.gs ∨ g ∉ p.s.vis

theorem pgs_refl (p : PState W) : PGs p p := ⟨fun _ m => m, fun _ m => Or.inl m⟩

theorem pgs_trans {p q r : PState W} (h1 : PGs p q) (h2 : PGs q r) : PGs p r := by
  refine ⟨fun x m => h2.1 x (h1.1 x m), fun g m => ?_⟩
  rcases h2.2 g m with e | e
  · rcases h1.2 g e with e' | e'
    · exact Or.inl e'
    · exact Or.inr e'
  · exact Or.inr (fun m' => e (h1.1 g m'))

theorem pgs_pull (p : PState W) (u v : W) (hv : v ∉ p.s.vis) : PGs p (pull p u v) := by
  refine ⟨fun _ m => m, fun g m => ?_⟩
  have m' : g ∈ v :: p.s.gs := m
  rcases List.mem_cons.mp m' with e | e
  · exact Or.inr (by rw [e]; exact hv)
  · exact Or.inl e

theorem childStep_pgs (c : Cfg W) (rec : W → PState W → PState W)
    (hrec : ∀ v q, v ∉ q.s.vis → PGs q (rec v q)) (g : Bool) (u v : W) (q : PState W) :
    PGs q (childStep c rec g u v q) := by
  cases g with
  | false =>
    unfold childStep
    simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i hc
      exact hrec v q (by simpa using (Bool.and_eq_true_iff.mp hc).2)
    · exact pgs_refl _
  | true =>
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [childStep_pull c rec u v q hc]
      have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      exact pgs_trans (pgs_pull q u v hnv) (hrec v _ hnv)
    · rw [childStep_skip c rec u v q hc]
      exact pgs_refl _

theorem fold_pgs (c : Cfg W) (f : W → PState W → PState W)
    (hf : ∀ v q, v ∉ q.s.vis → PGs q (f v q)) (g : Bool) (u : W) (kids : List W) :
    ∀ acc : PState W, PGs acc (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc; exact pgs_refl _
  | cons v rest ih =>
    intro acc
    simp only [List.foldl_cons]
    exact pgs_trans (childStep_pgs c f hf g u v acc) (ih _)

theorem visit_pgs (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W), u ∉ p.s.vis →
    PGs p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p _; exact pgs_refl _
  | succ n ih =>
    intro u p hu
    simp only [visit]
    have h1 : PGs p (⟨enterStep c.t u p.s, p.par⟩ : PState W) :=
      ⟨fun x m => enterStep_vis c.t u p.s x m,
        fun g m => Or.inl (by have : g ∈ (enterStep c.t u p.s).gs := m
                              rwa [enterStep_gs] at this)⟩
    have pexit : ∀ q : PState W, PGs q (⟨exitStep u q.s, q.par⟩ : PState W) := by
      intro q
      refine ⟨fun x m => ?_, fun g m => Or.inl ?_⟩
      · show x ∈ (exitStep u q.s).vis
        rw [exitStep_vis]; exact m
      · have : g ∈ (exitStep u q.s).gs := m
        rwa [exitStep_gs] at this
    split
    · have h2 : PGs p (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) := h1
      exact pgs_trans h2 (pgs_trans
        (fold_pgs c (visit c n) (fun v q hv => ih v q hv) _ u (c.gsucc u) _) (pexit _))
    · exact pgs_trans h1 (pgs_trans
        (fold_pgs c (visit c n) (fun v q hv => ih v q hv) _ u
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _) (pexit _))

open Classical in
/-- The traversal with the *routine's* dispatch: the frame kind is the ancestor test
`isAncestor(u, t)` in the current tree, evaluated at the entry of `u`. -/
noncomputable def visitA (c : Cfg W) : Nat → W → PState W → PState W
  | 0, _, p => p
  | n + 1, u, p =>
    let p1 : PState W := { p with s := enterStep c.t u p.s }
    let g := decide (Anc0 p1.par c.t u)
    let p2 : PState W := if g then { p1 with par := clearKids c.root p1.par u } else p1
    let kids := if g then c.gsucc u else kidsOf c.vs p2.s.pre p2.par u
    let p3 := kids.foldl (fun q v => childStep c (visitA c n) g u v q) p2
    { p3 with s := exitStep u p3.s }

theorem childStep_ad (c : Cfg W) (rec rec' : W → PState W → PState W)
    (hrec : ∀ v q, v ∉ q.s.vis → AdInv c q → AdCtx c v q →
      AdInv c (rec v q) ∧ rec' v q = rec v q)
    (g : Bool) (u v : W) (q : PState W) (h : AdInv c q) (hu : u ∈ q.s.vis)
    (hg : g = true → u ∈ q.s.gs) (hng : g = false → u ∉ q.s.gs)
    (hk : g = false → v ∈ q.s.vis ∨ v ∈ q.s.gs ∨ q.par v = some u) :
    AdInv c (childStep c rec g u v q) ∧ childStep c rec' g u v q = childStep c rec g u v q := by
  cases g with
  | false =>
    unfold childStep
    simp only [Bool.false_eq_true, ite_false]
    split
    · rename_i hc
      have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      refine hrec v q hnv h ?_
      by_cases hvg : v ∈ q.s.gs
      · by_cases e : v = c.t
        · exact Or.inl e
        · rcases h.2.1 v hvg with h1 | ⟨w, hw, hwg, hwv⟩
          · exact absurd h1 e
          · exact Or.inr (Or.inr ⟨w, hw, hwv, Or.inl hvg⟩)
      · rcases hk rfl with m | m | m
        · exact absurd m hnv
        · exact absurd m hvg
        · exact Or.inr (Or.inr ⟨u, m, hu, Or.inr (hng rfl)⟩)
    · exact ⟨h, rfl⟩
  | true =>
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [childStep_pull c rec u v q hc, childStep_pull c rec' u v q hc]
      have hnv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      refine hrec v _ hnv (adinv_pull c q u v h ⟨hg rfl, hu⟩ hnv) ?_
      refine Or.inr (Or.inr ⟨u, ?_, hu, Or.inl (List.mem_cons_self ..)⟩)
      show setPar q.par v u v = some u
      simp [setPar]
    · rw [childStep_skip c rec u v q hc, childStep_skip c rec' u v q hc]
      exact ⟨h, rfl⟩

theorem fold_ad (c : Cfg W) (f f' : W → PState W → PState W)
    (hf : ∀ v q, v ∉ q.s.vis → AdInv c q → AdCtx c v q → AdInv c (f v q) ∧ f' v q = f v q)
    (hk : ∀ v q, v ∉ q.s.vis → PKeep q (f v q)) (hgs : ∀ v q, v ∉ q.s.vis → PGs q (f v q))
    (g : Bool) (u : W) (kids : List W) (acc0 : PState W) (hu0 : u ∈ acc0.s.vis)
    (hg : g = true → u ∈ acc0.s.gs) (hng : g = false → u ∉ acc0.s.gs)
    (hkids : g = false → ∀ v ∈ kids, acc0.par v = some u) :
    ∀ acc : PState W, PKeep acc0 acc → PGs acc0 acc → AdInv c acc →
      AdInv c (kids.foldl (fun q v => childStep c f g u v q) acc) ∧
      kids.foldl (fun q v => childStep c f' g u v q) acc =
        kids.foldl (fun q v => childStep c f g u v q) acc := by
  induction kids with
  | nil => intro acc _ _ h; exact ⟨h, rfl⟩
  | cons v rest ih =>
    intro acc pk pg h
    simp only [List.foldl_cons]
    have hu : u ∈ acc.s.vis := pk.2.1 u hu0
    have step := childStep_ad c f f' hf g u v acc h hu
      (fun e => pk.1 u (hg e))
      (fun e m => by
        rcases pg.2 u m with e' | e'
        · exact hng e e'
        · exact e' hu0)
      (fun e => by
        by_cases mv : v ∈ acc.s.vis
        · exact Or.inl mv
        · by_cases m : v ∈ acc.s.gs
          · exact Or.inr (Or.inl m)
          · exact Or.inr (Or.inr (pk.2.2 v mv m u hu0 (hkids e v (List.mem_cons_self ..)))))
    rw [step.2]
    exact ih (fun e w hw => hkids e w (List.mem_cons_of_mem _ hw)) _
      (pkeep_trans pk (childStep_pkeep c f hk g u v acc))
      (pgs_trans pg (childStep_pgs c f hgs g u v acc)) step.1

theorem adinv_exit (c : Cfg W) (u : W) (q : PState W) (h : AdInv c q) :
    AdInv c (⟨exitStep u q.s, q.par⟩ : PState W) := by
  have e1 : (exitStep u q.s).gs = q.s.gs := exitStep_gs u q.s
  have e2 : (exitStep u q.s).vis = q.s.vis := exitStep_vis u q.s
  obtain ⟨h0, hgp, hA1, hA2, hA3⟩ := h
  refine ⟨by show c.t ∈ (exitStep u q.s).gs; rw [e1]; exact h0, ?_, ?_, ?_, ?_⟩
  · intro v m
    have m' : v ∈ q.s.gs := by rw [← e1]; exact m
    rcases hgp v m' with h1 | ⟨w, hw, hg, hv⟩
    · exact Or.inl h1
    · exact Or.inr ⟨w, hw, by show w ∈ (exitStep u q.s).gs; rw [e1]; exact hg,
        by show w ∈ (exitStep u q.s).vis; rw [e2]; exact hv⟩
  · intro v m hv
    exact hA1 v (by rw [← e1]; exact m) (by rw [← e2]; exact hv)
  · intro v hv nm
    exact hA2 v (by rw [← e2]; exact hv) (fun m => nm (by show v ∈ (exitStep u q.s).gs; rw [e1]; exact m))
  · intro v hv ne w hw
    have := hA3 v (by rw [← e2]; exact hv) ne w hw
    show w ∈ (exitStep u q.s).vis
    rw [e2]; exact this

open Classical in
/-- **Dispatch adequacy of the insertion traversal.**  From a state satisfying the invariant, a call
entered in context, the traversal that tests `u ∈ gs` (the model `visit`) and the one that tests
current-tree descent from `t` (the routine's `isAncestor`, `visitA`) produce the same state, and the
invariant survives. -/
theorem visit_adq (c : Cfg W) : ∀ (n : Nat) (u : W) (p : PState W), u ∉ p.s.vis → AdInv c p →
    AdCtx c u p → AdInv c (visit c n u p) ∧ visitA c n u p = visit c n u p := by
  intro n
  induction n with
  | zero => intro u p _ h _; exact ⟨h, rfl⟩
  | succ n ih =>
    intro u p hu h hc
    have hf : ∀ v q, v ∉ q.s.vis → AdInv c q → AdCtx c v q →
        AdInv c (visit c n v q) ∧ visitA c n v q = visit c n v q := fun v q hv hq hcq => ih v q hv hq hcq
    have hk : ∀ v q, v ∉ q.s.vis → PKeep q (visit c n v q) := fun v q hv => visit_pkeep c n v q hv
    have hgs : ∀ v q, v ∉ q.s.vis → PGs q (visit c n v q) := fun v q hv => visit_pgs c n v q hv
    have test := adinv_test c p h u hc
    have h1 := adinv_enter c u p h hc
    have hu1 : u ∈ (enterStep c.t u p.s).vis := enterStep_visited c.t u p.s
    have gs1 : (enterStep c.t u p.s).gs = p.s.gs := enterStep_gs c.t u p.s
    by_cases hg : u ∈ p.s.gs
    · have hanc := test.mp hg
      have hd1 : decide (u ∈ (enterStep c.t u p.s).gs) = true := by rw [gs1]; exact decide_eq_true hg
      have hd2 : decide (Anc0 p.par c.t u) = true := decide_eq_true hanc
      have h2 := adinv_clear c u p h hu hg
      obtain ⟨hI, hE⟩ := fold_ad c (visit c n) (visitA c n) hf hk hgs true u (c.gsucc u)
        (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState W) hu1
        (fun _ => by show u ∈ (enterStep c.t u p.s).gs; rw [gs1]; exact hg)
        (fun e => by cases e) (fun e => by cases e) _ (pkeep_refl _) (pgs_refl _) h2
      unfold visit visitA
      dsimp only
      rw [hd1, hd2]
      simp only [if_true]
      rw [hE]
      exact ⟨adinv_exit c u _ hI, rfl⟩
    · have hnanc : ¬ Anc0 p.par c.t u := fun a => hg (test.mpr a)
      have hd1 : decide (u ∈ (enterStep c.t u p.s).gs) = false := by
        rw [gs1]; exact decide_eq_false hg
      have hd2 : decide (Anc0 p.par c.t u) = false := decide_eq_false hnanc
      obtain ⟨hI, hE⟩ := fold_ad c (visit c n) (visitA c n) hf hk hgs false u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u)
        (⟨enterStep c.t u p.s, p.par⟩ : PState W) hu1
        (fun e => by cases e) (fun _ => by show u ∉ (enterStep c.t u p.s).gs; rw [gs1]; exact hg)
        (fun _ v m => mem_kidsOf_par c.vs _ _ u v m) _ (pkeep_refl _) (pgs_refl _) h1
      unfold visit visitA
      dsimp only
      rw [hd1, hd2]
      simp only [Bool.false_eq_true, if_false]
      rw [hE]
      exact ⟨adinv_exit c u _ hI, rfl⟩

omit [DecidableEq W] in
/-- the invariant holds at the start of the run: only `t` is a graph-search vertex, nothing is
visited -/
theorem adinv_init (c : Cfg W) (p : PState W) (hg : p.s.gs = [c.t]) (hv : p.s.vis = []) :
    AdInv c p := by
  refine ⟨by rw [hg]; exact List.mem_cons_self .., ?_, ?_, ?_, ?_⟩
  · intro v m
    rw [hg] at m
    exact Or.inl (List.mem_singleton.mp m)
  · intro v _ m; rw [hv] at m; cases m
  · intro v m; rw [hv] at m; cases m
  · intro v m; rw [hv] at m; cases m

/-- **(E2) The graph search runs exactly at the current-tree descendants of `y`.**  The whole
insertion run, from the initial state (`gs = [y]`, nothing visited) at the virtual root, is the same
whether the frame kind is decided by membership in `gs` (the model) or by the ancestor test
`isAncestor(u, y)` in the current tree (the routine), at every entry of the recursion. -/
theorem e2_dispatch_adequate (c : Cfg W) (n : Nat) (p : PState W) (hg : p.s.gs = [c.t])
    (hv : p.s.vis = []) (hr : p.par c.root = none) :
    visitA c n c.root p = visit c n c.root p :=
  (visit_adq c n c.root p (by rw [hv]; simp) (adinv_init c p hg hv) (Or.inr (Or.inl ⟨rfl, hr⟩))).2

end LNF.Reducible.DfsIns
