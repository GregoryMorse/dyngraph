module

import LNF.DfsFramework

public section

/-! Pure finite-graph semantics for the stamp bookkeeping of `insHybridDFS`
    (`dfs.py`, Yang et al. Algorithm 7).  The state records `pre`/`post`, the
    visited list, the mutable window bound `chi = ci[1]`, the clock `ts`, and a
    stamp log of every `ts` assignment.  `InsInv` is the discovery/finish
    uniqueness invariant; `enterStep`/`exitStep` are the two stamp-writing
    points of the recursion.  Nothing here assumes the desired output jungle. -/

set_option autoImplicit false

namespace LNF.Reducible.DfsIns

universe u
variable {V : Type u} [DecidableEq V]

structure IState (V : Type u) where
  pre : V → Nat
  post : V → Nat
  vis : List V
  chi : Nat
  ts : Nat
  /-- every clock assignment, `(v, false)` = pre, `(v, true)` = post -/
  log : List (V × Bool)
  /-- graph-search frames: `t` and every vertex re-hung by a graph search; the python test
      `isAncestor(u, t)` is proved equal to membership here (dispatch adequacy). -/
  gs : List V

@[expose] def upd (f : V → Nat) (u : V) (n : Nat) : V → Nat :=
  fun v => if v = u then n else f v

@[expose] def stamp (s : IState V) (e : V × Bool) : Nat :=
  if e.2 then s.post e.1 else s.pre e.1

/-- entry of `u` with target `t`: `visited.add(u)`; `pre[u] := ts` when `pre[u] >= pre[t]`. -/
@[expose] def enterStep (t u : V) (s : IState V) : IState V :=
  let s1 := { s with vis := u :: s.vis }
  if s.pre t ≤ s.pre u then
    { s1 with pre := upd s.pre u s.ts, ts := s.ts + 1, log := s.log ++ [(u, false)] }
  else s1

/-- exit of `u`: `post[u] := ts` when `post[u] <= ci[1]`. -/
@[expose] def exitStep (u : V) (s : IState V) : IState V :=
  if s.post u ≤ s.chi then
    { s with post := upd s.post u s.ts, ts := s.ts + 1, log := s.log ++ [(u, true)] }
  else s

structure InsInv (c0 : Nat) (s : IState V) : Prop where
  len : s.ts = c0 + s.log.length
  nodup : s.log.Nodup
  range : ∀ e ∈ s.log, c0 ≤ stamp s e ∧ stamp s e < s.ts
  inj : ∀ e ∈ s.log, ∀ e' ∈ s.log, stamp s e = stamp s e' → e = e'
  preVis : ∀ v, (v, false) ∈ s.log → v ∈ s.vis

theorem upd_same (f : V → Nat) (u : V) (n : Nat) : upd f u n u = n := by simp [upd]
theorem upd_other (f : V → Nat) (u v : V) (n : Nat) (h : v ≠ u) : upd f u n v = f v := by
  simp [upd, h]

theorem insInv_empty (c0 : Nat) (pre post : V → Nat) (chi : Nat) (gs : List V) :
    InsInv c0 ({ pre := pre, post := post, vis := [], chi := chi, ts := c0, log := [], gs := gs } : IState V) := by
  constructor <;> simp

/-- First preservation theorem: entering a fresh vertex preserves the stamp invariant. -/
theorem enterStep_inv (c0 : Nat) (t u : V) (s : IState V) (h : InsInv c0 s)
    (fresh : u ∉ s.vis) : InsInv c0 (enterStep t u s) := by
  have notPre : (u, false) ∉ s.log := fun m => fresh (h.preVis u m)
  unfold enterStep
  by_cases g : s.pre t ≤ s.pre u
  · simp only [g, ite_true]
    have hnew : ∀ e ∈ s.log, stamp
        ({ s with vis := u :: s.vis, pre := upd s.pre u s.ts, ts := s.ts + 1,
                  log := s.log ++ [(u, false)] } : IState V) e = stamp s e := by
      intro e m
      obtain ⟨v, b⟩ := e
      cases b
      · have : v ≠ u := fun hv => notPre (hv ▸ m)
        simp [stamp, upd_other _ _ _ _ this]
      · simp [stamp]
    have hu : stamp
        ({ s with vis := u :: s.vis, pre := upd s.pre u s.ts, ts := s.ts + 1,
                  log := s.log ++ [(u, false)] } : IState V) (u, false) = s.ts := by
      simp [stamp, upd_same]
    constructor
    · simp [h.len] <;> omega
    · rw [List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      intro a ma b mb
      simp at mb
      subst mb
      intro heq; subst heq; exact notPre ma
    · intro e m
      rw [List.mem_append] at m
      rcases m with m | m
      · have := h.range e m
        rw [hnew e m]; simp; omega
      · simp at m; subst m; rw [hu]; simp [h.len] <;> omega
    · intro e m e' m' heq
      rw [List.mem_append] at m m'
      rcases m with m | m <;> rcases m' with m' | m'
      · rw [hnew e m, hnew e' m'] at heq; exact h.inj e m e' m' heq
      · simp at m'; subst m'; rw [hnew e m, hu] at heq
        have := (h.range e m).2; omega
      · simp at m; subst m; rw [hnew e' m', hu] at heq
        have := (h.range e' m').2; omega
      · simp at m m'; subst m; subst m'; rfl
    · intro v m
      rw [List.mem_append] at m
      rcases m with m | m
      · exact List.mem_cons_of_mem _ (h.preVis v m)
      · simp at m; subst m; simp
  · simp only [g, ite_false]
    exact ⟨h.len, h.nodup, h.range, h.inj,
      fun v m => List.mem_cons_of_mem _ (h.preVis v m)⟩

/-- Entering never moves the window bound and never decreases the clock. -/
theorem enterStep_chi (t u : V) (s : IState V) : (enterStep t u s).chi = s.chi := by
  unfold enterStep; split <;> rfl

theorem enterStep_ts_mono (t u : V) (s : IState V) : s.ts ≤ (enterStep t u s).ts := by
  unfold enterStep; split <;> simp

theorem enterStep_visited (t u : V) (s : IState V) : u ∈ (enterStep t u s).vis := by
  unfold enterStep; split <;> simp

/-- Finish preserves the invariant, given the finish event is fresh. -/
theorem exitStep_inv (c0 : Nat) (u : V) (s : IState V) (h : InsInv c0 s)
    (fresh : (u, true) ∉ s.log) : InsInv c0 (exitStep u s) := by
  unfold exitStep
  by_cases g : s.post u ≤ s.chi
  · simp only [g, ite_true]
    have hnew : ∀ e ∈ s.log, stamp
        ({ s with post := upd s.post u s.ts, ts := s.ts + 1,
                  log := s.log ++ [(u, true)] } : IState V) e = stamp s e := by
      intro e m
      obtain ⟨v, b⟩ := e
      cases b
      · simp [stamp]
      · have : v ≠ u := fun hv => fresh (hv ▸ m)
        simp [stamp, upd_other _ _ _ _ this]
    have hu : stamp
        ({ s with post := upd s.post u s.ts, ts := s.ts + 1,
                  log := s.log ++ [(u, true)] } : IState V) (u, true) = s.ts := by
      simp [stamp, upd_same]
    constructor
    · simp [h.len] <;> omega
    · rw [List.nodup_append]
      refine ⟨h.nodup, by simp, ?_⟩
      intro a ma b mb
      simp at mb
      subst mb
      intro heq; subst heq; exact fresh ma
    · intro e m
      rw [List.mem_append] at m
      rcases m with m | m
      · have := h.range e m
        rw [hnew e m]; simp; omega
      · simp at m; subst m; rw [hu]; simp [h.len] <;> omega
    · intro e m e' m' heq
      rw [List.mem_append] at m m'
      rcases m with m | m <;> rcases m' with m' | m'
      · rw [hnew e m, hnew e' m'] at heq; exact h.inj e m e' m' heq
      · simp at m'; subst m'; rw [hnew e m, hu] at heq
        have := (h.range e m).2; omega
      · simp at m; subst m; rw [hnew e' m', hu] at heq
        have := (h.range e' m').2; omega
      · simp at m m'; subst m; subst m'; rfl
    · intro v m
      rw [List.mem_append] at m
      rcases m with m | m
      · exact h.preVis v m
      · simp at m
  · simp only [g, ite_false]; exact h


/-! ## Recursive visit (snapshot children) -/

structure PState (V : Type u) where
  s : IState V
  par : V → Option V

/-- Static data: finite vertex carrier, graph successor lists, target `t`, window start `c0`. -/
structure Cfg (V : Type u) where
  vs : List V
  gsucc : V → List V
  t : V
  c0 : Nat
  /-- the virtual root (children of a graph-search frame are first re-hung under it) -/
  root : V

/-- `ancWalk par n x y`: walk from `x` up the parents seeking `y` (so `y` is an ancestor of `x`). -/
def ancWalk (par : V → Option V) : Nat → V → V → Bool
  | 0, _, _ => false
  | n + 1, x, y => if x = y then true else
      match par x with
      | none => false
      | some q => ancWalk par n q y

/-- tree children in DFS order (ascending current `pre`): the python child lists are
    maintained in discovery order, and the tree search needs exactly that order
    (checked empirically: an arbitrary tree-child order yields invalid results). -/
@[expose] def sortPre (pre : V → Nat) (l : List V) : List V :=
  l.mergeSort (fun a b => decide (pre a ≤ pre b))

@[expose] def kidsOf (vs : List V) (pre : V → Nat) (par : V → Option V) (u : V) : List V :=
  sortPre pre (vs.filter (fun v => decide (par v = some u)))

theorem mem_kidsOf (vs : List V) (pre : V → Nat) (par : V → Option V) (u v : V)
    (m : v ∈ kidsOf vs pre par u) : v ∈ vs := by
  unfold kidsOf sortPre at m
  exact (List.mem_filter.mp ((List.mergeSort_perm _ _).mem_iff.mp m)).1

@[expose] def clearKids (root : V) (par : V → Option V) (u : V) : V → Option V :=
  fun v => if par v = some u then some root else par v

@[expose] def setPar (par : V → Option V) (v u : V) : V → Option V :=
  fun w => if w = v then some u else par w

@[expose] def overlap (c : Cfg V) (s : IState V) (v : V) : Bool :=
  decide (s.pre v ≤ s.chi) && decide (c.c0 ≤ s.post v)

@[expose] def subsetCi (c : Cfg V) (s : IState V) (v : V) : Bool :=
  decide (s.pre v ≤ c.c0) && decide (s.chi ≤ s.post v)

/-- One child of `u` (`g` = graph-search frame), calling `rec` for the descent. -/
@[expose] def childStep (c : Cfg V) (rec : V → PState V → PState V) (g : Bool) (u v : V) (p : PState V) :
    PState V :=
  if g then
    if overlap c p.s v && !subsetCi c p.s v && decide (v ∉ p.s.vis) then
      rec v { s := { p.s with chi := max p.s.chi (p.s.post v), gs := v :: p.s.gs }, par := setPar p.par v u }
    else p
  else
    if overlap c p.s v && decide (v ∉ p.s.vis) then rec v p else p

@[expose] def visit (c : Cfg V) : Nat → V → PState V → PState V
  | 0, _, p => p
  | n + 1, u, p =>
    let p1 : PState V := { p with s := enterStep c.t u p.s }
    let g := decide (u ∈ p1.s.gs)
    let p2 : PState V := if g then { p1 with par := clearKids c.root p1.par u } else p1
    let kids := if g then c.gsucc u else kidsOf c.vs p2.s.pre p2.par u
    let p3 := kids.foldl (fun q v => childStep c (visit c n) g u v q) p2
    { p3 with s := exitStep u p3.s }

@[expose] def FinVis (s : IState V) : Prop := ∀ v, (v, true) ∈ s.log → v ∈ s.vis

@[expose] def Good (c0 : Nat) (p : PState V) : Prop := InsInv c0 p.s ∧ FinVis p.s

/-- Extension relation: the run only grows `vis`/`log`, and new events are for previously
    unvisited vertices. -/
@[expose] def Rel (c0 : Nat) (p0 p : PState V) : Prop :=
  Good c0 p ∧ (∀ x ∈ p0.s.vis, x ∈ p.s.vis) ∧ (∀ e ∈ p0.s.log, e ∈ p.s.log) ∧
    (∀ e ∈ p.s.log, e ∉ p0.s.log → e.1 ∉ p0.s.vis) ∧ p0.s.chi ≤ p.s.chi ∧
    (∀ v, ((v, false) ∈ p.s.log → (v, false) ∈ p0.s.log) → p.s.pre v = p0.s.pre v) ∧
    (∀ v, ((v, true) ∈ p.s.log → (v, true) ∈ p0.s.log) → p.s.post v = p0.s.post v)

theorem rel_refl (c0 : Nat) (p : PState V) (h : Good c0 p) : Rel c0 p p :=
  ⟨h, fun _ m => m, fun _ m => m, fun _ _ n => absurd ‹_› n,
    Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl⟩

theorem rel_trans (c0 : Nat) (p0 p1 p2 : PState V) (a : Rel c0 p0 p1) (b : Rel c0 p1 p2) :
    Rel c0 p0 p2 := by
  refine ⟨b.1, fun x m => b.2.1 x (a.2.1 x m), fun e m => b.2.2.1 e (a.2.2.1 e m), ?_,
    Nat.le_trans a.2.2.2.2.1 b.2.2.2.2.1, ?_, ?_⟩
  · intro e m n
    by_cases m1 : e ∈ p1.s.log
    · exact a.2.2.2.1 e m1 n
    · intro hv
      exact b.2.2.2.1 e m m1 (a.2.1 _ hv)
  · intro v hv
    have hb := b.2.2.2.2.2.1 v (fun m => a.2.2.1 _ (hv m))
    have ha := a.2.2.2.2.2.1 v (fun m => hv (b.2.2.1 _ m))
    exact hb.trans ha
  · intro v hv
    have hb := b.2.2.2.2.2.2 v (fun m => a.2.2.1 _ (hv m))
    have ha := a.2.2.2.2.2.2 v (fun m => hv (b.2.2.1 _ m))
    exact hb.trans ha


theorem foldl_rel (c0 : Nat) (f : PState V → V → PState V) (kids : List V) :
    ∀ (p2 acc : PState V), Rel c0 p2 acc →
      (∀ v ∈ kids, ∀ q, Good c0 q → Rel c0 q (f q v)) →
      Rel c0 p2 (kids.foldl f acc) := by
  induction kids with
  | nil => intro p2 acc h _; exact h
  | cons v rest ih =>
    intro p2 acc h hf
    simp only [List.foldl_cons]
    apply ih p2 _ _ (fun w m => hf w (List.mem_cons_of_mem _ m))
    exact rel_trans c0 _ _ _ h (hf v (List.mem_cons_self) acc h.1)

theorem childStep_rel (c : Cfg V) (rec : V → PState V → PState V)
    (hrec : ∀ v q, Good c.c0 q → v ∉ q.s.vis → Rel c.c0 q (rec v q))
    (g : Bool) (u v : V) (q : PState V) (hq : Good c.c0 q) :
    Rel c.c0 q (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      exact hrec v q hq hv
    · rw [if_neg hc]; exact rel_refl _ _ hq
  · simp only [ite_true]
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      have hq' : Good c.c0 (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs }, setPar q.par v u⟩ : PState V) := by
        obtain ⟨⟨a, b, c', d, e⟩, f⟩ := hq
        exact ⟨⟨a, b, c', d, e⟩, f⟩
      have r1 : Rel c.c0 q (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs }, setPar q.par v u⟩ : PState V) :=
        ⟨hq', fun _ m => m, fun _ m => m, fun _ _ n => absurd ‹_› n,
          Nat.le_max_left _ _, fun _ _ => rfl, fun _ _ => rfl⟩
      exact rel_trans _ _ _ _ r1 (hrec v _ hq' hv)
    · rw [if_neg hc]; exact rel_refl _ _ hq


theorem enterStep_log (t u : V) (s : IState V) :
    ∀ e ∈ (enterStep t u s).log, e ∈ s.log ∨ e = (u, false) := by
  intro e m
  unfold enterStep at m
  split at m
  · simp at m; rcases m with m | m <;> simp [m]
  · simp at m; exact Or.inl m

theorem enterStep_log_sup (t u : V) (s : IState V) : ∀ e ∈ s.log, e ∈ (enterStep t u s).log := by
  intro e m; unfold enterStep; split <;> simp [m]

theorem enterStep_vis (t u : V) (s : IState V) :
    ∀ x ∈ s.vis, x ∈ (enterStep t u s).vis := by
  intro x m; unfold enterStep; split <;> simp [m]

theorem exitStep_log (u : V) (s : IState V) :
    ∀ e ∈ (exitStep u s).log, e ∈ s.log ∨ e = (u, true) := by
  intro e m
  unfold exitStep at m
  split at m
  · simp at m; rcases m with m | m <;> simp [m]
  · exact Or.inl m

theorem exitStep_log_sup (u : V) (s : IState V) : ∀ e ∈ s.log, e ∈ (exitStep u s).log := by
  intro e m; unfold exitStep; split <;> simp [m]

theorem exitStep_vis (u : V) (s : IState V) : (exitStep u s).vis = s.vis := by
  unfold exitStep; split <;> rfl

theorem enterStep_post (t u : V) (s : IState V) : (enterStep t u s).post = s.post := by
  unfold enterStep; split <;> rfl

theorem enterStep_pre_frame {c0 : Nat} (t u : V) (s : IState V) (hu : u ∉ s.vis) (h : InsInv c0 s) (v : V)
    (hv : (v, false) ∈ (enterStep t u s).log → (v, false) ∈ s.log) :
    (enterStep t u s).pre v = s.pre v := by
  unfold enterStep at hv ⊢
  by_cases g : s.pre t ≤ s.pre u
  · simp only [g, ite_true] at hv ⊢
    by_cases e : v = u
    · subst e
      exact absurd (h.preVis v (hv (by simp))) hu
    · simp [upd_other _ _ _ _ e]
  · simp only [g, ite_false]

theorem exitStep_chi (u : V) (s : IState V) : (exitStep u s).chi = s.chi := by
  unfold exitStep; split <;> rfl

theorem exitStep_pre (u : V) (s : IState V) : (exitStep u s).pre = s.pre := by
  unfold exitStep; split <;> rfl

theorem exitStep_post_frame (u : V) (s : IState V) (hf : (u, true) ∉ s.log) (v : V)
    (hv : (v, true) ∈ (exitStep u s).log → (v, true) ∈ s.log) :
    (exitStep u s).post v = s.post v := by
  unfold exitStep at hv ⊢
  by_cases g : s.post u ≤ s.chi
  · simp only [g, ite_true] at hv ⊢
    by_cases e : v = u
    · subst e
      exact absurd (hv (by simp)) hf
    · simp [upd_other _ _ _ _ e]
  · simp only [g, ite_false]

theorem enter_rel (c : Cfg V) (p : PState V) (u : V) (hp : Good c.c0 p) (hu : u ∉ p.s.vis) :
    Rel c.c0 p ⟨enterStep c.t u p.s, p.par⟩ := by
  refine ⟨⟨enterStep_inv c.c0 c.t u p.s hp.1 hu, ?_⟩, enterStep_vis c.t u p.s,
    enterStep_log_sup c.t u p.s, ?_, ?_, ?_, ?_⟩
  · intro v m
    rcases enterStep_log c.t u p.s _ m with m | m
    · exact enterStep_vis c.t u p.s _ (hp.2 v m)
    · simp at m
  · intro e m n
    rcases enterStep_log c.t u p.s e m with m | m
    · exact absurd m n
    · subst m; exact hu
  · rw [enterStep_chi]; exact Nat.le_refl _
  · intro v hv; exact enterStep_pre_frame c.t u p.s hu hp.1 v hv
  · intro v _; rw [enterStep_post]

theorem finish_rel (c : Cfg V) (p p3 : PState V) (u : V) (hp : Good c.c0 p) (hu : u ∉ p.s.vis)
    (hu3 : u ∈ p3.s.vis) (h3 : Rel c.c0 p p3) (hf3 : (u, true) ∉ p3.s.log) :
    Rel c.c0 p ⟨exitStep u p3.s, p3.par⟩ := by
  refine ⟨⟨exitStep_inv c.c0 u p3.s h3.1.1 hf3, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v m
    rw [exitStep_vis]
    rcases exitStep_log u p3.s _ m with m | m
    · exact h3.1.2 v m
    · simp at m; subst m; exact hu3
  · intro x m; rw [exitStep_vis]; exact h3.2.1 x m
  · intro e m; exact exitStep_log_sup u p3.s e (h3.2.2.1 e m)
  · intro e m n
    rcases exitStep_log u p3.s e m with m | m
    · exact h3.2.2.2.1 e m n
    · subst m; exact hu
  · rw [exitStep_chi]; exact h3.2.2.2.2.1
  · intro v hv
    rw [exitStep_pre]
    exact h3.2.2.2.2.2.1 v (fun m => hv (exitStep_log_sup u p3.s _ m))
  · intro v hv
    rw [exitStep_post_frame u p3.s hf3 v (fun m => h3.2.2.1 _ (hv m))]
    exact h3.2.2.2.2.2.2 v (fun m => hv (exitStep_log_sup u p3.s _ m))


/-- Main stamp theorem: a visit of a fresh vertex preserves the stamp invariant and only
    stamps vertices that were unvisited at entry. -/
theorem visit_rel (c : Cfg V) : ∀ (n : Nat) (u : V) (p : PState V), Good c.c0 p →
    u ∉ p.s.vis → Rel c.c0 p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p hp _; exact rel_refl _ _ hp
  | succ n ih =>
    intro u p hp hu
    have e1 := enter_rel c p u hp hu
    generalize hq : (⟨enterStep c.t u p.s, p.par⟩ : PState V) = p1 at e1
    have hs1 : p1.s = enterStep c.t u p.s := by rw [← hq]
    have hf1 : (u, true) ∉ p1.s.log := by
      intro m
      rw [hs1] at m
      rcases enterStep_log c.t u p.s _ m with m | m
      · exact hu (hp.2 u m)
      · simp at m
    have hu1 : u ∈ p1.s.vis := by rw [hs1]; unfold enterStep; split <;> simp
    have key : ∀ p2 : PState V, p2.s = p1.s → ∀ kids : List V,
        Rel c.c0 p ⟨exitStep u (kids.foldl (fun q v => childStep c (visit c n)
          (decide (u ∈ p1.s.gs)) u v q) p2).s,
          (kids.foldl (fun q v => childStep c (visit c n)
          (decide (u ∈ p1.s.gs)) u v q) p2).par⟩ := by
      intro p2 hs2 kids
      have r2 : Rel c.c0 p p2 := by
        obtain ⟨a, b, c', d, e, f, g'⟩ := e1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold Good; rw [hs2]; exact a
        · rw [hs2]; exact b
        · rw [hs2]; exact c'
        · rw [hs2]; exact d
        · rw [hs2]; exact e
        · rw [hs2]; exact f
        · rw [hs2]; exact g'
      have r23 : Rel c.c0 p2 (kids.foldl (fun q v => childStep c (visit c n)
          (decide (u ∈ p1.s.gs)) u v q) p2) := by
        apply foldl_rel c.c0 _ kids p2 p2 (rel_refl _ _ r2.1)
        intro v _ q hq
        exact childStep_rel c (visit c n) (fun w q' hq' hw => ih w q' hq' hw) _ u v q hq
      have r3 := rel_trans _ _ _ _ r2 r23
      refine finish_rel c p _ u hp hu ?_ r3 ?_
      · exact r23.2.1 u (by rw [hs2]; exact hu1)
      · intro m
        by_cases m2 : (u, true) ∈ p2.s.log
        · rw [hs2] at m2; exact hf1 m2
        · exact r23.2.2.2.1 _ m m2 (by rw [hs2]; exact hu1)
    subst hq
    simp only [visit]
    split
    · exact key ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ rfl _
    · exact key _ rfl _


/-! ## Window containment of entered vertices -/

/-- Every vertex entered during `p → q` overlapped the (final) window, judged on the
    timestamps it had in `p`. -/
@[expose] def Win (c : Cfg V) (p q : PState V) : Prop :=
  ∀ x ∈ q.s.vis, x ∉ p.s.vis → p.s.pre x ≤ q.s.chi ∧ c.c0 ≤ p.s.post x

@[expose] def Chk (c : Cfg V) (q : PState V) (v : V) : Prop :=
  q.s.pre v ≤ q.s.chi ∧ c.c0 ≤ q.s.post v

theorem win_refl (c : Cfg V) (p : PState V) : Win c p p := fun _ m n => absurd m n

theorem frame_unvisited (c0 : Nat) (p q : PState V) (h : Rel c0 p q) (x : V) (hx : x ∉ q.s.vis) :
    q.s.pre x = p.s.pre x ∧ q.s.post x = p.s.post x :=
  ⟨h.2.2.2.2.2.1 x (fun m => absurd (h.1.1.preVis x m) hx),
   h.2.2.2.2.2.2 x (fun m => absurd (h.1.2 x m) hx)⟩

theorem win_trans (c : Cfg V) (p q r : PState V) (a : Rel c.c0 p q) (b : Rel c.c0 q r)
    (w1 : Win c p q) (w2 : Win c q r) : Win c p r := by
  intro x m n
  by_cases mq : x ∈ q.s.vis
  · have := w1 x mq n
    exact ⟨Nat.le_trans this.1 b.2.2.2.2.1, this.2⟩
  · have := w2 x m mq
    have fr := frame_unvisited c.c0 p q a x mq
    rw [fr.1] at this; rw [fr.2] at this
    exact this

theorem childStep_win (c : Cfg V) (rec : V → PState V → PState V)
    (hrec : ∀ v q, Good c.c0 q → v ∉ q.s.vis → Chk c q v → Rel c.c0 q (rec v q) ∧ Win c q (rec v q))
    (g : Bool) (u v : V) (q : PState V) (hq : Good c.c0 q) :
    Win c q (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      have ho : Chk c q v := by
        have := (Bool.and_eq_true_iff.mp hc).1
        simpa [overlap, Chk] using this
      exact (hrec v q hq hv ho).2
    · rw [if_neg hc]; exact win_refl _ _
  · simp only [ite_true]
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      have ho : Chk c q v := by
        have := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1).1
        simpa [overlap, Chk] using this
      have hq' : Good c.c0 (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs }, setPar q.par v u⟩ : PState V) := by
        obtain ⟨⟨a, b, c', d, e⟩, f⟩ := hq
        exact ⟨⟨a, b, c', d, e⟩, f⟩
      have ho' : Chk c (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs }, setPar q.par v u⟩ : PState V) v :=
        ⟨Nat.le_trans ho.1 (Nat.le_max_left _ _), ho.2⟩
      have w := (hrec v _ hq' hv ho').2
      intro x m n
      have := w x m n
      exact ⟨this.1, this.2⟩
    · rw [if_neg hc]; exact win_refl _ _


theorem loop_rel_win (c : Cfg V) (n : Nat)
    (ih : ∀ (u : V) (p : PState V), Good c.c0 p → u ∉ p.s.vis → Chk c p u →
      Win c p (visit c n u p))
    (g : Bool) (u : V) (kids : List V) :
    ∀ (p2 acc : PState V), Rel c.c0 p2 acc → Win c p2 acc →
      Rel c.c0 p2 (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) ∧
      Win c p2 (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) := by
  induction kids with
  | nil => intro p2 acc h w; exact ⟨h, w⟩
  | cons v rest ihk =>
    intro p2 acc h w
    simp only [List.foldl_cons]
    have hr : ∀ v q, Good c.c0 q → v ∉ q.s.vis → Rel c.c0 q (visit c n v q) :=
      fun v q hq hv => visit_rel c n v q hq hv
    have r := childStep_rel c (visit c n) hr g u v acc h.1
    have wn := childStep_win c (visit c n)
      (fun v q hq hv ho => ⟨hr v q hq hv, ih v q hq hv ho⟩) g u v acc h.1
    exact ihk p2 _ (rel_trans _ _ _ _ h r) (win_trans c _ _ _ h r w wn)

/-- Entered vertices overlap the final window (on their entry timestamps). -/
theorem visit_win (c : Cfg V) : ∀ (n : Nat) (u : V) (p : PState V), Good c.c0 p →
    u ∉ p.s.vis → Chk c p u → Win c p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p _ _ _; exact win_refl _ _
  | succ n ih =>
    intro u p hp hu hchk
    have e1 := enter_rel c p u hp hu
    generalize hq : (⟨enterStep c.t u p.s, p.par⟩ : PState V) = p1 at e1
    have hs1 : p1.s = enterStep c.t u p.s := by rw [← hq]
    have hu1 : u ∈ p1.s.vis := by rw [hs1]; unfold enterStep; split <;> simp
    have hf1 : (u, true) ∉ p1.s.log := by
      intro m
      rw [hs1] at m
      rcases enterStep_log c.t u p.s _ m with m | m
      · exact hu (hp.2 u m)
      · simp at m
    have key : ∀ p2 : PState V, p2.s = p1.s → ∀ kids : List V,
        Win c p ⟨exitStep u (kids.foldl (fun q v => childStep c (visit c n)
          (decide (u ∈ p1.s.gs)) u v q) p2).s,
          (kids.foldl (fun q v => childStep c (visit c n)
          (decide (u ∈ p1.s.gs)) u v q) p2).par⟩ := by
      intro p2 hs2 kids
      have r2 : Rel c.c0 p p2 := by
        obtain ⟨a, b, c', d, e, f, g'⟩ := e1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold Good; rw [hs2]; exact a
        · rw [hs2]; exact b
        · rw [hs2]; exact c'
        · rw [hs2]; exact d
        · rw [hs2]; exact e
        · rw [hs2]; exact f
        · rw [hs2]; exact g'
      have w2 : Win c p p2 := by
        intro x m n
        rw [hs2, hs1] at m
        have mx : x = u := by
          unfold enterStep at m
          split at m <;> simp at m <;> (first | exact m.elim id (fun h => absurd h n) | exact m | exact absurd m n)
        subst mx
        rw [hs2, hs1, enterStep_chi]
        exact hchk
      have lr := loop_rel_win c n ih (decide (u ∈ p1.s.gs)) u kids p2 p2
        (rel_refl _ _ r2.1) (win_refl _ _)
      have w3 := win_trans c _ _ _ r2 lr.1 w2 lr.2
      intro x m n
      simp only [exitStep_vis, exitStep_chi] at m ⊢
      exact w3 x m n
    subst hq
    simp only [visit]
    split
    · exact key ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ rfl _
    · exact key _ rfl _


/-! ## Stamp guards: pre-stamps happen at `pre >= c0`, post-stamps at `post <= chi` -/

@[expose] def Ev (c : Cfg V) (p q : PState V) : Prop :=
  ∀ e ∈ q.s.log, e ∉ p.s.log →
    (e.2 = false → c.c0 ≤ p.s.pre e.1) ∧ (e.2 = true → p.s.post e.1 ≤ q.s.chi)

theorem ev_refl (c : Cfg V) (p : PState V) : Ev c p p := fun _ m n => absurd m n

theorem tinv_of_rel (c : Cfg V) (p q : PState V) (h : Rel c.c0 p q) (t0 : c.c0 ≤ p.s.pre c.t) :
    c.c0 ≤ q.s.pre c.t := by
  by_cases m : (c.t, false) ∈ q.s.log
  · have := (h.1.1.range _ m).1
    simpa [stamp] using this
  · rw [h.2.2.2.2.2.1 c.t (fun x => absurd x m)]; exact t0

theorem ev_trans (c : Cfg V) (p q r : PState V) (a : Rel c.c0 p q) (b : Rel c.c0 q r)
    (e1 : Ev c p q) (e2 : Ev c q r) : Ev c p r := by
  intro e m n
  by_cases mq : e ∈ q.s.log
  · have := e1 e mq n
    exact ⟨this.1, fun h => Nat.le_trans (this.2 h) b.2.2.2.2.1⟩
  · have hv : e.1 ∉ q.s.vis := b.2.2.2.1 e m mq
    have fr := frame_unvisited c.c0 p q a e.1 hv
    have := e2 e m mq
    exact ⟨fun h => by rw [← fr.1]; exact this.1 h, fun h => by rw [← fr.2]; exact this.2 h⟩

theorem enterStep_new (t u : V) (s : IState V) (e : V × Bool) (m : e ∈ (enterStep t u s).log)
    (n : e ∉ s.log) : e = (u, false) ∧ s.pre t ≤ s.pre u := by
  unfold enterStep at m
  by_cases g : s.pre t ≤ s.pre u
  · simp only [g, ite_true] at m
    rcases List.mem_append.mp m with m | m
    · exact absurd m n
    · simp at m; exact ⟨m, g⟩
  · simp only [g, ite_false] at m; exact absurd m n

theorem exitStep_new (u : V) (s : IState V) (e : V × Bool) (m : e ∈ (exitStep u s).log)
    (n : e ∉ s.log) : e = (u, true) ∧ s.post u ≤ s.chi := by
  unfold exitStep at m
  by_cases g : s.post u ≤ s.chi
  · simp only [g, ite_true] at m
    rcases List.mem_append.mp m with m | m
    · exact absurd m n
    · simp at m; exact ⟨m, g⟩
  · simp only [g, ite_false] at m; exact absurd m n

theorem enter_ev (c : Cfg V) (p : PState V) (u : V) (t0 : c.c0 ≤ p.s.pre c.t) :
    Ev c p ⟨enterStep c.t u p.s, p.par⟩ := by
  intro e m n
  have := enterStep_new c.t u p.s e m n
  obtain ⟨rfl, g⟩ := this
  refine ⟨fun _ => Nat.le_trans t0 g, fun h => by simp at h⟩

theorem finish_ev (c : Cfg V) (p p3 : PState V) (u : V) (h3 : Rel c.c0 p p3)
    (hf3 : (u, true) ∉ p3.s.log) (e3 : Ev c p p3) :
    Ev c p ⟨exitStep u p3.s, p3.par⟩ := by
  intro e m n
  by_cases m3 : e ∈ p3.s.log
  · have := e3 e m3 n
    exact ⟨this.1, fun h => by
      have := this.2 h
      show _ ≤ (exitStep u p3.s).chi
      rw [exitStep_chi]; exact this⟩
  · obtain ⟨rfl, g⟩ := exitStep_new u p3.s e m m3
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    show _ ≤ (exitStep u p3.s).chi
    rw [exitStep_chi]
    have fr : p3.s.post u = p.s.post u := h3.2.2.2.2.2.2 u (fun mm => absurd mm hf3)
    show p.s.post u ≤ _
    rw [← fr]; exact g


theorem childStep_ev (c : Cfg V) (rec : V → PState V → PState V)
    (hrec : ∀ v q, Good c.c0 q → v ∉ q.s.vis → c.c0 ≤ q.s.pre c.t →
      Rel c.c0 q (rec v q) ∧ Ev c q (rec v q))
    (g : Bool) (u v : V) (q : PState V) (hq : Good c.c0 q) (t0 : c.c0 ≤ q.s.pre c.t) :
    Ev c q (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      exact (hrec v q hq hv t0).2
    · rw [if_neg hc]; exact ev_refl _ _
  · simp only [ite_true]
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      have hv : v ∉ q.s.vis := by simpa using (Bool.and_eq_true_iff.mp hc).2
      have hq' : Good c.c0 (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs }, setPar q.par v u⟩ : PState V) := by
        obtain ⟨⟨a, b, c', d, e⟩, f⟩ := hq
        exact ⟨⟨a, b, c', d, e⟩, f⟩
      have r1 : Rel c.c0 q (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs }, setPar q.par v u⟩ : PState V) :=
        ⟨hq', fun _ m => m, fun _ m => m, fun _ _ n => absurd ‹_› n,
          Nat.le_max_left _ _, fun _ _ => rfl, fun _ _ => rfl⟩
      have e1 : Ev c q (⟨{ q.s with chi := max q.s.chi (q.s.post v), gs := v :: q.s.gs }, setPar q.par v u⟩ : PState V) :=
        fun _ m n => absurd m n
      have w := hrec v _ hq' hv t0
      exact ev_trans c _ _ _ r1 w.1 e1 w.2
    · rw [if_neg hc]; exact ev_refl _ _

theorem loop_ev (c : Cfg V) (n : Nat)
    (ih : ∀ (u : V) (p : PState V), Good c.c0 p → u ∉ p.s.vis → c.c0 ≤ p.s.pre c.t →
      Ev c p (visit c n u p))
    (g : Bool) (u : V) (kids : List V) :
    ∀ (p2 acc : PState V), Rel c.c0 p2 acc → Ev c p2 acc → c.c0 ≤ p2.s.pre c.t →
      Ev c p2 (kids.foldl (fun q v => childStep c (visit c n) g u v q) acc) := by
  induction kids with
  | nil => intro p2 acc h w _; exact w
  | cons v rest ihk =>
    intro p2 acc h w t0
    simp only [List.foldl_cons]
    have hr : ∀ v q, Good c.c0 q → v ∉ q.s.vis → Rel c.c0 q (visit c n v q) :=
      fun v q hq hv => visit_rel c n v q hq hv
    have ta := tinv_of_rel c _ _ h t0
    have r := childStep_rel c (visit c n) hr g u v acc h.1
    have wn := childStep_ev c (visit c n)
      (fun v q hq hv ht => ⟨hr v q hq hv, ih v q hq hv ht⟩) g u v acc h.1 ta
    exact ihk p2 _ (rel_trans _ _ _ _ h r) (ev_trans c _ _ _ h r w wn) t0

theorem visit_ev (c : Cfg V) : ∀ (n : Nat) (u : V) (p : PState V), Good c.c0 p →
    u ∉ p.s.vis → c.c0 ≤ p.s.pre c.t → Ev c p (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p _ _ _; exact ev_refl _ _
  | succ n ih =>
    intro u p hp hu t0
    have e1 := enter_rel c p u hp hu
    have ev1 := enter_ev c p u t0
    generalize hq : (⟨enterStep c.t u p.s, p.par⟩ : PState V) = p1 at e1 ev1
    have hs1 : p1.s = enterStep c.t u p.s := by rw [← hq]
    have hu1 : u ∈ p1.s.vis := by rw [hs1]; unfold enterStep; split <;> simp
    have hf1 : (u, true) ∉ p1.s.log := by
      intro m
      rw [hs1] at m
      rcases enterStep_log c.t u p.s _ m with m | m
      · exact hu (hp.2 u m)
      · simp at m
    have key : ∀ p2 : PState V, p2.s = p1.s → ∀ kids : List V,
        Ev c p ⟨exitStep u (kids.foldl (fun q v => childStep c (visit c n)
          (decide (u ∈ p1.s.gs)) u v q) p2).s,
          (kids.foldl (fun q v => childStep c (visit c n)
          (decide (u ∈ p1.s.gs)) u v q) p2).par⟩ := by
      intro p2 hs2 kids
      have r2 : Rel c.c0 p p2 := by
        obtain ⟨a, b, c', d, e, f, g'⟩ := e1
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold Good; rw [hs2]; exact a
        · rw [hs2]; exact b
        · rw [hs2]; exact c'
        · rw [hs2]; exact d
        · rw [hs2]; exact e
        · rw [hs2]; exact f
        · rw [hs2]; exact g'
      have ev2 : Ev c p p2 := by
        intro e m n; rw [hs2] at m ⊢; exact ev1 e m n
      have t2 : c.c0 ≤ p2.s.pre c.t := by rw [hs2]; exact tinv_of_rel c _ _ e1 t0
      have lw := loop_rel_win c n (fun u p hp hu ho => visit_win c n u p hp hu ho)
        (decide (u ∈ p1.s.gs)) u kids p2 p2 (rel_refl _ _ r2.1) (win_refl _ _)
      have le := loop_ev c n (fun u p hp hu ht => ih u p hp hu ht)
        (decide (u ∈ p1.s.gs)) u kids p2 p2 (rel_refl _ _ r2.1) (ev_refl _ _) t2
      have r3 := rel_trans _ _ _ _ r2 lw.1
      have ev3 := ev_trans c _ _ _ r2 lw.1 ev2 le
      refine finish_ev c p _ u r3 ?_ ev3
      intro m
      by_cases m2 : (u, true) ∈ p2.s.log
      · rw [hs2] at m2; exact hf1 m2
      · exact lw.1.2.2.2.1 _ m m2 (by rw [hs2]; exact hu1)
    subst hq
    simp only [visit]
    split
    · exact key ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ rfl _
    · exact key _ rfl _


/-- Every newly stamped vertex lay in the final window `[c0, chi]` on its old stamps. -/
theorem visit_stamped_window (c : Cfg V) (n : Nat) (u : V) (p : PState V) (hp : Good c.c0 p)
    (hu : u ∉ p.s.vis) (hchk : Chk c p u) (t0 : c.c0 ≤ p.s.pre c.t) :
    ∀ e ∈ (visit c n u p).s.log, e ∉ p.s.log →
      (e.2 = false → c.c0 ≤ p.s.pre e.1 ∧ p.s.pre e.1 ≤ (visit c n u p).s.chi) ∧
      (e.2 = true → c.c0 ≤ p.s.post e.1 ∧ p.s.post e.1 ≤ (visit c n u p).s.chi) := by
  intro e m n'
  have r := visit_rel c n u p hp hu
  have w := visit_win c n u p hp hu hchk
  have ev := visit_ev c n u p hp hu t0 e m n'
  have hv : e.1 ∉ p.s.vis := r.2.2.2.1 e m n'
  obtain ⟨v, b⟩ := e
  cases b
  · have mv : v ∈ (visit c n u p).s.vis := r.1.1.preVis v m
    exact ⟨fun _ => ⟨ev.1 rfl, (w v mv hv).1⟩, fun h => by simp at h⟩
  · have mv : v ∈ (visit c n u p).s.vis := r.1.2 v m
    exact ⟨fun h => by simp at h, fun _ => ⟨(w v mv hv).2, ev.2 rfl⟩⟩

/-- Frame: a vertex whose old stamps lie outside the final window keeps both stamps. -/
theorem visit_outside (c : Cfg V) (n : Nat) (u : V) (p : PState V) (hp : Good c.c0 p)
    (hu : u ∉ p.s.vis) (hchk : Chk c p u) (t0 : c.c0 ≤ p.s.pre c.t) (v : V)
    (out : ¬ ((c.c0 ≤ p.s.pre v ∧ p.s.pre v ≤ (visit c n u p).s.chi) ∨
              (c.c0 ≤ p.s.post v ∧ p.s.post v ≤ (visit c n u p).s.chi))) :
    (visit c n u p).s.pre v = p.s.pre v ∧ (visit c n u p).s.post v = p.s.post v := by
  have r := visit_rel c n u p hp hu
  have sw := visit_stamped_window c n u p hp hu hchk t0
  constructor
  · apply r.2.2.2.2.2.1 v
    intro m
    refine Classical.byContradiction fun nm => ?_
    have := (sw _ m nm).1 rfl
    exact out (Or.inl this)
  · apply r.2.2.2.2.2.2 v
    intro m
    refine Classical.byContradiction fun nm => ?_
    have := (sw _ m nm).2 rfl
    exact out (Or.inr this)


/-- `early_pre`: entries before the window start are unchanged. -/
theorem visit_early_pre (c : Cfg V) (n : Nat) (u : V) (p : PState V) (hp : Good c.c0 p)
    (hu : u ∉ p.s.vis) (t0 : c.c0 ≤ p.s.pre c.t) (v : V) (early : p.s.pre v < c.c0) :
    (visit c n u p).s.pre v = p.s.pre v := by
  have r := visit_rel c n u p hp hu
  have ev := visit_ev c n u p hp hu t0
  apply r.2.2.2.2.2.1 v
  intro m
  refine Classical.byContradiction fun nm => ?_
  have : c.c0 ≤ p.s.pre v := (ev _ m nm).1 rfl
  omega


/-! ## Fuel adequacy (termination) -/

@[expose] def cnt (c : Cfg V) (p : PState V) : Nat := c.vs.countP (fun x => decide (x ∉ p.s.vis))

theorem countP_lt_of_witness (l : List V) (P Q : V → Bool) (h : ∀ x ∈ l, P x = true → Q x = true)
    (w : ∃ x ∈ l, Q x = true ∧ P x = false) : l.countP P < l.countP Q := by
  induction l with
  | nil => obtain ⟨x, hx, _⟩ := w; simp at hx
  | cons a rest ih =>
    rw [List.countP_cons, List.countP_cons]
    have hrest : ∀ x ∈ rest, P x = true → Q x = true := fun x m => h x (List.mem_cons_of_mem _ m)
    obtain ⟨x, hx, hq, hp⟩ := w
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hle : rest.countP P ≤ rest.countP Q := List.countP_mono_left hrest
      simp [hq, hp]; omega
    · have := ih hrest ⟨x, hx', hq, hp⟩
      have hav := h a (List.mem_cons_self)
      by_cases pa : P a = true
      · simp [pa, hav pa]; omega
      · by_cases qa : Q a = true <;> simp [pa, qa] <;> omega

theorem cnt_mono (c : Cfg V) (p q : PState V) (h : ∀ x ∈ p.s.vis, x ∈ q.s.vis) : cnt c q ≤ cnt c p := by
  unfold cnt
  apply List.countP_mono_left
  intro x _ hx
  simp at hx ⊢
  exact fun m => hx (h x m)

theorem cnt_lt (c : Cfg V) (p q : PState V) (u : V) (hu : u ∈ c.vs) (hnot : u ∉ p.s.vis)
    (h : ∀ x ∈ p.s.vis, x ∈ q.s.vis) (hq : u ∈ q.s.vis) : cnt c q < cnt c p := by
  unfold cnt
  apply countP_lt_of_witness
  · intro x _ hx; simp at hx ⊢; exact fun m => hx (h x m)
  · exact ⟨u, hu, by simpa using hnot, by simpa using hq⟩


theorem childStep_fuel (c : Cfg V) (n m' : Nat)
    (ih : ∀ (w : V) (q : PState V), Good c.c0 q → w ∈ c.vs → w ∉ q.s.vis → cnt c q ≤ n →
      visit c n w q = visit c m' w q)
    (g : Bool) (u v : V) (acc : PState V) (hq : Good c.c0 acc) (hc : cnt c acc ≤ n)
    (hv : v ∈ c.vs) :
    childStep c (visit c n) g u v acc = childStep c (visit c m') g u v acc := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : (overlap c acc.s v && decide (v ∉ acc.s.vis)) = true
    · rw [if_pos h, if_pos h]
      have hn : v ∉ acc.s.vis := by simpa using (Bool.and_eq_true_iff.mp h).2
      exact ih v acc hq hv hn hc
    · rw [if_neg h, if_neg h]
  · simp only [ite_true]
    by_cases h : (overlap c acc.s v && !subsetCi c acc.s v && decide (v ∉ acc.s.vis)) = true
    · rw [if_pos h, if_pos h]
      have hn : v ∉ acc.s.vis := by simpa using (Bool.and_eq_true_iff.mp h).2
      have hq' : Good c.c0 (⟨{ acc.s with chi := max acc.s.chi (acc.s.post v), gs := v :: acc.s.gs }, setPar acc.par v u⟩ : PState V) := by
        obtain ⟨⟨a, b, c', d, e⟩, f⟩ := hq
        exact ⟨⟨a, b, c', d, e⟩, f⟩
      exact ih v _ hq' hv hn hc
    · rw [if_neg h, if_neg h]

theorem fold_fuel (c : Cfg V) (n m' : Nat)
    (ih : ∀ (w : V) (q : PState V), Good c.c0 q → w ∈ c.vs → w ∉ q.s.vis → cnt c q ≤ n →
      visit c n w q = visit c m' w q)
    (g : Bool) (u : V) (kids : List V) (hk : ∀ v ∈ kids, v ∈ c.vs) :
    ∀ (p2 acc : PState V), Rel c.c0 p2 acc → cnt c p2 ≤ n →
      kids.foldl (fun q v => childStep c (visit c n) g u v q) acc =
      kids.foldl (fun q v => childStep c (visit c m') g u v q) acc := by
  induction kids with
  | nil => intros; rfl
  | cons v rest ihk =>
    intro p2 acc h hc
    simp only [List.foldl_cons]
    have ca : cnt c acc ≤ n := Nat.le_trans (cnt_mono c _ _ h.2.1) hc
    rw [childStep_fuel c n m' ih g u v acc h.1 ca (hk v (List.mem_cons_self))]
    have hr : ∀ v q, Good c.c0 q → v ∉ q.s.vis → Rel c.c0 q (visit c m' v q) := fun v q hq hv =>
      visit_rel c m' v q hq hv
    exact ihk (fun v m => hk v (List.mem_cons_of_mem _ m)) p2 _
      (rel_trans _ _ _ _ h (childStep_rel c (visit c m') hr g u v acc h.1)) hc


/-- Fuel adequacy: `cnt` (the number of unvisited vertices) fuel suffices, so the recursion
    terminates and more fuel changes nothing. -/
theorem visit_fuel (c : Cfg V) (hs : ∀ u, ∀ v ∈ c.gsucc u, v ∈ c.vs) :
    ∀ (n m : Nat) (u : V) (p : PState V), n ≤ m → Good c.c0 p → u ∈ c.vs → u ∉ p.s.vis →
      cnt c p ≤ n → visit c n u p = visit c m u p := by
  intro n
  induction n with
  | zero =>
    intro m u p _ _ hu hnv hc
    exfalso
    have : 0 < cnt c p := List.countP_pos_iff.mpr ⟨u, hu, by simpa using hnv⟩
    omega
  | succ n ih =>
    intro m u p hnm hp hu hnv hc
    cases m with
    | zero => omega
    | succ m' =>
      have e1 := enter_rel c p u hp hnv
      have c1 : cnt c ⟨enterStep c.t u p.s, p.par⟩ < cnt c p :=
        cnt_lt c p _ u hu hnv e1.2.1 (enterStep_visited c.t u p.s)
      have hn' : n ≤ m' := by omega
      have ih' : ∀ (w : V) (q : PState V), Good c.c0 q → w ∈ c.vs → w ∉ q.s.vis → cnt c q ≤ n →
          visit c n w q = visit c m' w q := fun w q hq hw hnq hcq => ih m' w q hn' hq hw hnq hcq
      have hcn : cnt c ⟨enterStep c.t u p.s, p.par⟩ ≤ n := by omega
      simp only [visit]
      split
      · have := fold_fuel c n m' ih' (decide (u ∈ (enterStep c.t u p.s).gs)) u (c.gsucc u) (hs u)
          ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩
          ⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ (rel_refl _ _ ⟨e1.1.1, e1.1.2⟩) hcn
        rw [this]
      · have := fold_fuel c n m' ih' (decide (u ∈ (enterStep c.t u p.s).gs)) u
          (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) (fun v m => mem_kidsOf _ _ _ _ _ m)
          ⟨enterStep c.t u p.s, p.par⟩ ⟨enterStep c.t u p.s, p.par⟩ (rel_refl _ _ e1.1) hcn
        rw [this]


/-! ## Tree edges are graph edges -/

/-- every parent edge `w -> v` is a graph edge -/
@[expose] def TE (c : Cfg V) (q : PState V) : Prop := ∀ v w, q.par v = some w → v ∈ c.gsucc w

theorem te_clear (c : Cfg V) (hroot : ∀ v, v ∈ c.gsucc c.root) (q : PState V) (u : V) (h : TE c q) :
    TE c ⟨q.s, clearKids c.root q.par u⟩ := by
  intro v w m
  unfold clearKids at m
  by_cases e : q.par v = some u
  · simp only [e, ite_true, Option.some.injEq] at m
    subst m; exact hroot v
  · simp only [e, ite_false] at m; exact h v w m

theorem childStep_te (c : Cfg V) (rec : V → PState V → PState V)
    (hrec : ∀ v q, TE c q → TE c (rec v q)) (g : Bool) (u v : V) (hv : g = true → v ∈ c.gsucc u)
    (q : PState V) (h : TE c q) : TE c (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    by_cases hc : (overlap c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]; exact hrec v q h
    · rw [if_neg hc]; exact h
  · simp only [ite_true]
    by_cases hc : (overlap c q.s v && !subsetCi c q.s v && decide (v ∉ q.s.vis)) = true
    · rw [if_pos hc]
      apply hrec
      intro x w m
      unfold setPar at m
      by_cases e : x = v
      · subst e; simp at m; subst m; exact hv rfl
      · simp only [e, ite_false] at m; exact h x w m
    · rw [if_neg hc]; exact h

theorem fold_te (c : Cfg V) (f : V → PState V → PState V) (hf : ∀ v q, TE c q → TE c (f v q))
    (g : Bool) (u : V) (kids : List V) (hk : g = true → ∀ v ∈ kids, v ∈ c.gsucc u) :
    ∀ acc : PState V, TE c acc →
      TE c (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc h; exact h
  | cons v rest ih =>
    intro acc h
    simp only [List.foldl_cons]
    exact ih (fun gt w m => hk gt w (List.mem_cons_of_mem _ m)) _
      (childStep_te c f hf g u v (fun gt => hk gt v (List.mem_cons_self)) acc h)

theorem visit_te (c : Cfg V) (hroot : ∀ v, v ∈ c.gsucc c.root) : ∀ (n : Nat) (u : V) (p : PState V), TE c p → TE c (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p h; exact h
  | succ n ih =>
    intro u p h
    simp only [visit]
    split
    · rename_i hg
      exact fold_te c (visit c n) ih _ u (c.gsucc u) (fun _ v m => m) _
        (te_clear c hroot ⟨enterStep c.t u p.s, p.par⟩ u h)
    · rename_i hg
      exact fold_te c (visit c n) ih _ u _ (fun gt => absurd gt hg) _ h


/-! ## Children of unvisited vertices are original -/

theorem childStep_vis_mono (c : Cfg V) (rec : V → PState V → PState V)
    (hrec : ∀ v q, ∀ x ∈ q.s.vis, x ∈ (rec v q).s.vis) (g : Bool) (u v : V) (q : PState V) :
    ∀ x ∈ q.s.vis, x ∈ (childStep c rec g u v q).s.vis := by
  intro x m
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact hrec v q x m
    · exact m
  · simp only [ite_true]
    split
    · exact hrec v _ x m
    · exact m

theorem fold_vis_mono (c : Cfg V) (f : V → PState V → PState V)
    (hf : ∀ v q, ∀ x ∈ q.s.vis, x ∈ (f v q).s.vis) (g : Bool) (u : V) (kids : List V) :
    ∀ acc : PState V, ∀ x ∈ acc.s.vis, x ∈ (kids.foldl (fun q v => childStep c f g u v q) acc).s.vis := by
  induction kids with
  | nil => intro acc x m; exact m
  | cons v rest ih =>
    intro acc x m
    simp only [List.foldl_cons]
    exact ih _ x (childStep_vis_mono c f hf g u v acc x m)

theorem visit_vis_mono (c : Cfg V) : ∀ (n : Nat) (u : V) (p : PState V),
    ∀ x ∈ p.s.vis, x ∈ (visit c n u p).s.vis := by
  intro n
  induction n with
  | zero => intro u p x m; exact m
  | succ n ih =>
    intro u p x m
    simp only [visit]
    have m1 : x ∈ (enterStep c.t u p.s).vis := enterStep_vis c.t u p.s x m
    split
    · rw [exitStep_vis]
      exact fold_vis_mono c (visit c n) ih _ u (c.gsucc u) _ x m1
    · rw [exitStep_vis]
      exact fold_vis_mono c (visit c n) ih _ u _ _ x m1

/-- children of an unvisited vertex are its original children -/
@[expose] def PI (root : V) (par0 : V → Option V) (q : PState V) : Prop :=
  ∀ v w, q.par v = some w → w ∉ q.s.vis → w = root ∨ par0 v = some w

theorem childStep_pi (c : Cfg V) (root : V) (par0 : V → Option V) (rec : V → PState V → PState V)
    (hrec : ∀ v q, PI root par0 q → PI root par0 (rec v q)) (g : Bool) (u v : V)
    (q : PState V) (hu : g = true → u ∈ q.s.vis) (h : PI root par0 q) :
    PI root par0 (childStep c rec g u v q) := by
  unfold childStep
  cases g
  · simp only [Bool.false_eq_true, ite_false]
    split
    · exact hrec v q h
    · exact h
  · simp only [ite_true]
    split
    · apply hrec
      intro x w m nv
      unfold setPar at m
      by_cases e : x = v
      · simp only [e, ite_true, Option.some.injEq] at m
        subst m; exact absurd (hu rfl) nv
      · simp only [e, ite_false] at m
        exact h x w m nv
    · exact h

theorem fold_pi (c : Cfg V) (root : V) (par0 : V → Option V) (f : V → PState V → PState V)
    (hf : ∀ v q, PI root par0 q → PI root par0 (f v q))
    (hvis : ∀ v q, ∀ x ∈ q.s.vis, x ∈ (f v q).s.vis) (g : Bool) (u : V) (kids : List V) :
    ∀ acc : PState V, (g = true → u ∈ acc.s.vis) → PI root par0 acc →
      PI root par0 (kids.foldl (fun q v => childStep c f g u v q) acc) := by
  induction kids with
  | nil => intro acc _ h; exact h
  | cons v rest ih =>
    intro acc hu h
    simp only [List.foldl_cons]
    apply ih
    · intro gt
      exact childStep_vis_mono c f hvis g u v acc u (hu gt)
    · exact childStep_pi c root par0 f hf g u v acc hu h

theorem visit_pi (c : Cfg V) (par0 : V → Option V) : ∀ (n : Nat) (u : V) (p : PState V),
    PI c.root par0 p → PI c.root par0 (visit c n u p) := by
  intro n
  induction n with
  | zero => intro u p h; exact h
  | succ n ih =>
    intro u p h
    simp only [visit]
    have hvis := visit_vis_mono c n
    have hu1 : u ∈ (enterStep c.t u p.s).vis := enterStep_visited c.t u p.s
    have h1 : PI c.root par0 (⟨enterStep c.t u p.s, p.par⟩ : PState V) := by
      intro v w m nv
      exact h v w m (fun mem => nv (enterStep_vis c.t u p.s w mem))
    have pexit : ∀ q : PState V, PI c.root par0 q → PI c.root par0 (⟨exitStep u q.s, q.par⟩ : PState V) := by
      intro q hq v w m nv
      have : w ∉ q.s.vis := by rw [exitStep_vis] at nv; exact nv
      exact hq v w m this
    split
    · have h2 : PI c.root par0 (⟨enterStep c.t u p.s, clearKids c.root p.par u⟩ : PState V) := by
        intro v w m nv
        unfold clearKids at m
        by_cases e : p.par v = some u
        · simp only [e, ite_true, Option.some.injEq] at m
          exact Or.inl m.symm
        · simp only [e, ite_false] at m
          exact h1 v w m nv
      exact pexit _ (fold_pi c c.root par0 (visit c n) ih hvis (decide (u ∈ (enterStep c.t u p.s).gs)) u
        (c.gsucc u) _ (fun _ => hu1) h2)
    · exact pexit _ (fold_pi c c.root par0 (visit c n) ih hvis (decide (u ∈ (enterStep c.t u p.s).gs)) u
        (kidsOf c.vs (enterStep c.t u p.s).pre p.par u) _ (fun gt => absurd gt ‹_›) h1)

end LNF.Reducible.DfsIns
