module

public import LNF.Irreducible.SglDirect
public import LNF.Irreducible.SglReachUnder

public section

/-! Direct SGL as a program (round M02, part 2): the model and the reach-under lemma.

`sreedhar_gao_lee_loops`, read as pseudo-code (`SGL_PROOF_PLAN.md` section 4), processes the dominator levels from
the deepest to `0`.  At level `i` it does, for each level-`i` vertex `n` in arbitrary order (`VStep`):

* collect the union-find representatives `find z` of the predecessors of `n`;
* representatives that are not dominated by `n` and are DFS descendants of `n` raise the level flag;
* the representatives dominated by `n` (other than `n`) seed the reach-under worklist, whose result is
  `RUIn.Body` (`ru_run_final` proves that every terminating run returns exactly this closure, `ru_run_exists`
  that one exists), the loop body of `n`; every body element gets parent `n`, its class is unioned into `n`
  and `n` becomes `REDUCIBLE`.

If the flag is set, the strongly connected components of the quotient graph on the level-`≥ i` classes are
collected (`SccStep`; the SCC routine is the cited black box: it returns the partition into components); each
non-trivial component gets its preorder-least class as header, `IRREDUCIBLE` for its classes, and the other
classes listed as the header's cluster.

The union-find is abstract: `find` has unit (`alpha(n)`) cost, as the paper states. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The arrays of `sreedhar_gao_lee_loops`: union-find representative, cluster list (`loopHeaders`),
loop parent (`none` is `0`) and loop type (0 `NONHEADER`, 1 `SELF`, 2 `REDUCIBLE`, 3 `IRREDUCIBLE`). -/
structure SglSt where
  find : Nat → Nat
  cl : Nat → Nat → Prop
  par : Nat → Option Nat
  typ : Nat → Nat

def updN (f : Nat → Nat) (n v : Nat) : Nat → Nat := fun x => if x = n then v else f x

namespace SglCtx
variable (g : SglCtx)

/-- The reach-under instance read from the state. -/
@[expose] def RUs (s : SglSt) : RUIn where
  pred := fun y z => g.C.edge z y
  ext := fun y z => ∃ u, s.cl y u ∧ g.C.edge z u
  rep := s.find
  anc := g.C.jungle.Anc

/-- The seeds of the worklist for header `n`: representatives of its predecessors, dominated by `n`. -/
@[expose] def seeds (s : SglSt) (n m : Nat) : Prop :=
  (∃ z, g.C.edge z n ∧ m = s.find z) ∧ m ≠ n ∧ g.Dm n m

/-- The trigger of the level flag: a representative that `n` does not dominate but is a DFS descendant of `n`. -/
def flagTrig (s : SglSt) (n : Nat) : Prop :=
  ∃ z, g.C.edge z n ∧ s.find z ≠ n ∧ ¬ g.Dm n (s.find z) ∧ g.C.jungle.Anc n (s.find z)

/-- One level-`i` vertex `n`. -/
def VStep (s s' : SglSt) (n : Nat) : Prop :=
  s'.cl = s.cl ∧
  ((∃ m, g.seeds s n m) →
    (∀ u, s'.find u = if RUIn.Body (g.RUs s) n (g.seeds s n) (s.find u) then n else s.find u) ∧
    (∀ x, s'.par x = if RUIn.Body (g.RUs s) n (g.seeds s n) x then some n else s.par x) ∧
    s'.typ = updN s.typ n 2) ∧
  ((¬ ∃ m, g.seeds s n m) →
    s'.find = s.find ∧ s'.par = s.par ∧
    s'.typ = updN s.typ n (if ∃ z, g.C.edge z n ∧ s.find z = n then 1 else s.typ n))

/-- The phase 1 of a level: the vertices in the given order; the index is the accumulated flag. -/
inductive P1 : SglSt → List Nat → SglSt → Prop → Prop
  | nil (s : SglSt) : P1 s [] s False
  | cons {s s1 s' : SglSt} {n : Nat} {ns : List Nat} {fl : Prop} :
      g.VStep s s1 n → P1 s1 ns s' fl → P1 s (n :: ns) s' (fl ∨ g.flagTrig s n)

/-! ### Phase 1: the reach-under body of a level-`i` vertex -/

/-- Predecessor coverage of the classes at the start of level `i`: an edge entering a class from outside it
enters at the representative or at a listed cluster member. -/
@[expose] def PredCov (j : Nat) (s : SglSt) : Prop :=
  ∀ u z, u ∈ g.verts → j ≤ g.lv u → g.C.edge z u → ¬ g.Cmp j u z →
    g.C.edge z (s.find u) ∨ ∃ w, s.cl (s.find u) w ∧ g.C.edge z w

/-- The invariant `Inv j` (after all levels `≥ j`), restricted to the find/cluster data: representatives are
the preorder minima of the level components, edges entering a component land on its representative or a
listed cluster member, and every cluster list entry lies in the component of its header. -/
structure Inv (j : Nat) (s0 : SglSt) : Prop where
  A : ∀ u ∈ g.verts, j ≤ g.lv u → g.IsMin (g.Cmp j u) (s0.find u)
  B : ∀ u ∈ g.verts, g.lv u < j → s0.find u = u
  C : g.PredCov j s0
  D : ∀ y w, s0.cl y w → j ≤ g.lv y ∧ g.Cmp (g.lv y) y w

/-- The invariant at the start of level `i`. -/
abbrev Start (i : Nat) (s0 : SglSt) : Prop := g.Inv (i + 1) s0

/-- The union-find state during phase 1, after the level-`i` vertices of `D` have been processed. -/
@[expose] def FindP (i : Nat) (D : Nat → Prop) (s0 s : SglSt) : Prop :=
  ∀ u ∈ g.verts,
    (∃ a, D a ∧ (u = a ∨ NL g.C.edge g.r a u) ∧ s.find u = a) ∨
    ((∀ a, D a → u ≠ a ∧ ¬ NL g.C.edge g.r a u) ∧ s.find u = s0.find u)

structure P1Ctx (i : Nat) (s0 s : SglSt) (D : Nat → Prop) (n : Nat) : Prop where
  st : g.Start i s0
  fp : g.FindP i D s0 s
  cl : s.cl = s0.cl
  hD : ∀ a, D a → a ∈ g.verts ∧ g.lv a = i
  hn : n ∈ g.verts
  hl : g.lv n = i
  hnD : ¬ D n

variable {g}
variable {i : Nat} {s0 s : SglSt} {D : Nat → Prop} {n : Nat}

theorem nl_mem (hn : n ∈ g.verts) {v : Nat} (h : NL g.C.edge g.r n v) : v ∈ g.verts := by
  obtain ⟨_, m, ⟨em, _, _⟩, p⟩ := h
  exact g.mem_pred_reach (g.predc m n em hn) (reach_of_inside p)

theorem nl_lv (hn : n ∈ g.verts) {v : Nat} (h : NL g.C.edge g.r n v) : g.lv n < g.lv v :=
  nl_level g.C g.r g.verts (g.anc n hn) (g.anc v (nl_mem hn h)) hn h

/-- A vertex of `NL n` has not been merged into a processed vertex. -/
theorem P1Ctx.unmerged (h : g.P1Ctx i s0 s D n) {v : Nat} (nv : NL g.C.edge g.r n v) :
    ∀ a, D a → v ≠ a ∧ ¬ NL g.C.edge g.r a v := by
  intro a da
  obtain ⟨am, al⟩ := h.hD a da
  have vm := nl_mem h.hn nv
  have ne : n ≠ a := fun e => h.hnD (e ▸ da)
  refine ⟨?_, fun nl => nl_disjoint g.C g.r g.verts g.anc h.hn am vm ne (h.hl.trans al.symm) nv nl⟩
  intro e
  have := nl_lv h.hn nv
  rw [e, al, h.hl] at this
  omega

theorem P1Ctx.find_eq (h : g.P1Ctx i s0 s D n) {v : Nat} (nv : NL g.C.edge g.r n v) :
    s.find v = s0.find v := by
  have vm := nl_mem h.hn nv
  rcases h.fp v vm with ⟨a, da, hv, _⟩ | ⟨_, e⟩
  · rcases hv with e | nl
    · exact absurd e (h.unmerged nv a da).1
    · exact absurd nl (h.unmerged nv a da).2
  · exact e

theorem P1Ctx.gt (h : g.P1Ctx i s0 s D n) {v : Nat} (nv : NL g.C.edge g.r n v) : i + 1 ≤ g.lv v := by
  have h1 := nl_lv h.hn nv
  have h2 := h.hl
  omega

theorem P1Ctx.min (h : g.P1Ctx i s0 s D n) {v : Nat} (nv : NL g.C.edge g.r n v) :
    g.IsMin (g.Cmp (i + 1) v) (s.find v) := by
  rw [h.find_eq nv]
  exact h.st.A v (nl_mem h.hn nv) (h.gt nv)

/-- The representative of a loop vertex is a loop vertex. -/
theorem P1Ctx.find_nl (h : g.P1Ctx i s0 s D n) {v : Nat} (nv : NL g.C.edge g.r n v) :
    NL g.C.edge g.r n (s.find v) := by
  have hc : g.Cmp (g.lv n + 1) v (s.find v) := by rw [h.hl]; exact (h.min nv).1
  exact nl_class g.C g.r g.verts nv hc

theorem P1Ctx.find_fix (h : g.P1Ctx i s0 s D n) {v : Nat} (nv : NL g.C.edge g.r n v) :
    s0.find (s.find v) = s.find v := by
  have fv := h.find_nl nv
  have vm := nl_mem h.hn nv
  have fm := nl_mem h.hn fv
  have e2 : s.find (s.find v) = s0.find (s.find v) := h.find_eq fv
  have m1 := h.min nv
  have m2 := h.min fv
  rw [e2] at m2
  have set_eq : ∀ w, g.Cmp (i + 1) (s.find v) w ↔ g.Cmp (i + 1) v w := fun w =>
    ⟨fun c => sccJ_trans m1.1 c, fun c => sccJ_trans (sccJ_symm m1.1) c⟩
  have m3 : g.IsMin (g.Cmp (i + 1) (s.find v)) (s.find v) :=
    ⟨sccJ_refl (m1.1).2.1, fun w hw => m1.2 w ((set_eq w).1 hw)⟩
  have := g.isMin_unique m2 m3
  exact this

theorem P1Ctx.find_self (h : g.P1Ctx i s0 s D n) : s.find n = n := by
  rcases h.fp n h.hn with ⟨a, da, hv, _⟩ | ⟨_, e⟩
  · exfalso
    obtain ⟨am, al⟩ := h.hD a da
    rcases hv with e | nl
    · exact h.hnD (e ▸ da)
    · have := nl_lv am nl
      rw [al, h.hl] at this
      omega
  · rw [e]; exact h.st.B n h.hn (by rw [h.hl]; omega)

/-- A representative dominated by `n` is the representative of a vertex dominated by `n`. -/
theorem P1Ctx.dom_back (h : g.P1Ctx i s0 s D n) {z : Nat} (hz : z ∈ g.verts)
    (hd : g.Dm n (s.find z)) (zn : z ≠ n) : g.Dm n z := by
  rcases h.fp z hz with ⟨a, da, _, e⟩ | ⟨_, e⟩
  · exfalso
    obtain ⟨am, al⟩ := h.hD a da
    rw [e] at hd
    have ne : n ≠ a := fun e' => h.hnD (e' ▸ da)
    exact same_level_not_dom g.C g.r g.verts (g.anc n h.hn) (g.anc a am) ne h.hn (h.hl.trans al.symm) hd
  · rw [e] at hd
    by_cases lz : i + 1 ≤ g.lv z
    · have mz := h.st.A z hz lz
      have hl' : g.lv n = i := h.hl
      have u := sccJ_uniform_dom (d := n) mz.1 (show g.lv n < i + 1 by omega)
      exact u.2 hd
    · rw [h.st.B z hz (by omega)] at hd
      exact hd

/-- Soundness of the worklist: its body consists of representatives of loop vertices. -/
theorem body_sound (h : g.P1Ctx i s0 s D n) {y : Nat}
    (b : RUIn.Body (g.RUs s) n (g.seeds s n) y) : ∃ v, NL g.C.edge g.r n v ∧ y = s.find v := by
  induction b with
  | init sy =>
    obtain ⟨⟨z, ez, hz⟩, ne, dm⟩ := sy
    have zn : z ≠ n := fun e => ne (by rw [hz, e, h.find_self])
    have zmem : z ∈ g.verts := g.predc z n ez h.hn
    have dz : g.Dm n z := h.dom_back zmem (hz ▸ dm) zn
    exact ⟨z, ⟨zn, z, ⟨ez, zn, dz⟩, Reach.refl⟩, hz⟩
  | @step y z' _ st ih =>
    obtain ⟨v, nv, rfl⟩ := ih
    obtain ⟨z, hz, rfl, _, zn'⟩ := st
    have fv := h.find_nl nv
    have inNL : ∀ u, g.C.edge z u → NL g.C.edge g.r n u → NL g.C.edge g.r n z := by
      intro u e nu
      rcases nl_pred_closed g.C g.r nu e with c | c
      · exact absurd (by rw [c]; exact h.find_self) zn'
      · exact c
    have nz : NL g.C.edge g.r n z := by
      rcases hz with e | ⟨u, cu, e⟩
      · exact inNL _ e fv
      · have cu' : s0.cl (s.find v) u := by rw [← h.cl]; exact cu
        have cm0 := h.st.D _ _ cu'
        have cm : g.Cmp (i + 1) (s.find v) u := sccJ_mono cm0.1 cm0.2
        have hc : g.Cmp (g.lv n + 1) (s.find v) u := by
          have h2 : g.lv n = i := h.hl
          rw [h2]; exact cm
        exact inNL _ e (nl_class g.C g.r g.verts fv hc)
    exact ⟨z, nz, rfl⟩

/-! ### Completeness of the worklist -/

/-- Head-first reachability, to induct from the target backwards. -/
inductive HReach (R : Nat → Nat → Prop) : Nat → Nat → Prop
  | refl (x : Nat) : HReach R x x
  | head {x b y : Nat} : R x b → HReach R b y → HReach R x y

theorem HReach.trans {R : Nat → Nat → Prop} {x y z : Nat} (a : HReach R x y) (b : HReach R y z) :
    HReach R x z := by
  induction a with
  | refl => exact b
  | head e _ ih => exact HReach.head e (ih b)

theorem hreach_of_reach {R : Nat → Nat → Prop} {x y : Nat} (p : Reach R x y) : HReach R x y := by
  induction p with
  | refl => exact HReach.refl _
  | tail _ e ih => exact ih.trans (HReach.head e (HReach.refl _))

theorem reach_of_hreach {R : Nat → Nat → Prop} {x y : Nat} (p : HReach R x y) : Reach R x y := by
  induction p with
  | refl => exact Reach.refl
  | head e _ ih => exact reach_trans (Reach.tail Reach.refl e) ih

theorem P1Ctx.sameFind (h : g.P1Ctx i s0 s D n) {a b : Nat} (na : NL g.C.edge g.r n a)
    (nb : NL g.C.edge g.r n b) (c : g.Cmp (i + 1) a b) : s.find a = s.find b := by
  have m1 := h.min na
  have m2 := h.min nb
  exact g.isMin_unique m1 ⟨sccJ_trans c m2.1, fun w hw => m2.2 w (sccJ_trans (sccJ_symm c) hw)⟩

theorem seed_in_body (h : g.P1Ctx i s0 s D n) {m : Nat} (em : g.C.edge m n) (mn : m ≠ n)
    (dm : g.Dm n m) : RUIn.Body (g.RUs s) n (g.seeds s n) (s.find m) := by
  have nm : NL g.C.edge g.r n m := ⟨mn, m, ⟨em, mn, dm⟩, Reach.refl⟩
  have fm := h.find_nl nm
  exact RUIn.Body.init ⟨⟨m, em, rfl⟩, fm.1, nl_dom fm⟩

/-- Completeness: every representative of a loop vertex is in the body. -/
theorem body_complete (h : g.P1Ctx i s0 s D n) {v : Nat} (nv : NL g.C.edge g.r n v) :
    RUIn.Body (g.RUs s) n (g.seeds s n) (s.find v) := by
  obtain ⟨_, m, ⟨em, mn, dm⟩, p⟩ := nv
  have key : ∀ x m, HReach (inside g.C.edge (fun u => u ≠ n)) x m →
      g.C.edge m n → m ≠ n → g.Dm n m → RUIn.Body (g.RUs s) n (g.seeds s n) (s.find x) := by
    intro x m hx
    induction hx with
    | refl => intro em mn dm; exact seed_in_body h em mn dm
    | @head x b y e hb ih =>
      intro em mn dm
      have ih' := ih em mn dm
      have nb : NL g.C.edge g.r n b := ⟨e.2.1, y, ⟨em, mn, dm⟩, reach_of_hreach hb⟩
      have nx : NL g.C.edge g.r n x :=
        ⟨e.1, y, ⟨em, mn, dm⟩, reach_trans (Reach.tail Reach.refl e) (reach_of_hreach hb)⟩
      by_cases same : s.find x = s.find b
      · rw [same]; exact ih'
      · have ncmp : ¬ g.Cmp (i + 1) b x := fun c => same (h.sameFind nx nb (sccJ_symm c))
        have bm := nl_mem h.hn nb
        have cov := h.st.C b x bm (h.gt nb) e.2.2 ncmp
        have fx := h.find_nl nx
        have fxm := nl_mem h.hn fx
        have stp : (g.RUs s).step n (s.find b) (s.find x) := by
          refine ⟨x, ?_, rfl, dom_anc (g.anc _ fxm) (nl_dom fx), fx.1⟩
          rcases cov with c | ⟨w, cw, ew⟩
          · exact Or.inl (by rw [h.find_eq nb]; exact c)
          · exact Or.inr ⟨w, by rw [h.cl, h.find_eq nb]; exact cw, ew⟩
        exact RUIn.Body.step ih' stp
  exact key v m (hreach_of_reach p) em mn dm

theorem body_iff (h : g.P1Ctx i s0 s D n) (y : Nat) :
    RUIn.Body (g.RUs s) n (g.seeds s n) y ↔ ∃ v, NL g.C.edge g.r n v ∧ y = s.find v :=
  ⟨fun b => body_sound h b, fun ⟨v, nv, e⟩ => e ▸ body_complete h nv⟩

/-- Some seed exists exactly when `n` has a back-J source. -/
theorem hasSeed_iff (h : g.P1Ctx i s0 s D n) :
    (∃ m, g.seeds s n m) ↔ ∃ z, bj g.C.edge g.r n z := by
  constructor
  · rintro ⟨m, ⟨z, ez, hz⟩, ne, dm⟩
    have zn : z ≠ n := fun e => ne (by rw [hz, e, h.find_self])
    exact ⟨z, ez, zn, h.dom_back (g.predc z n ez h.hn) (hz ▸ dm) zn⟩
  · rintro ⟨z, ez, zn, dz⟩
    have nz : NL g.C.edge g.r n z := ⟨zn, z, ⟨ez, zn, dz⟩, Reach.refl⟩
    have fz := h.find_nl nz
    exact ⟨s.find z, ⟨z, ez, rfl⟩, fz.1, nl_dom fz⟩

/-! ### The union-find after one vertex, and after the whole phase 1 -/

theorem FindP.congr {D D' : Nat → Prop} (hD : ∀ a, D a ↔ D' a) (h : g.FindP i D s0 s) :
    g.FindP i D' s0 s := by
  intro u hu
  rcases h u hu with ⟨a, da, hv, e⟩ | ⟨hn, e⟩
  · exact Or.inl ⟨a, (hD a).1 da, hv, e⟩
  · exact Or.inr ⟨fun a da => hn a ((hD a).2 da), e⟩

/-- Bodies are exactly the representatives that are loop vertices. -/
theorem P1Ctx.body_not_D (h : g.P1Ctx i s0 s D n) {a : Nat} (da : D a)
    (b : RUIn.Body (g.RUs s) n (g.seeds s n) a) : False := by
  obtain ⟨v, nv, e⟩ := body_sound h b
  have fv := h.find_nl nv
  rw [← e] at fv
  obtain ⟨am, al⟩ := h.hD a da
  have := nl_lv h.hn fv
  have h2 := h.hl
  rw [al] at this
  omega

theorem P1Ctx.body_false (h : g.P1Ctx i s0 s D n) {u : Nat} (hu : u ∈ g.verts)
    (hun : u ≠ n ∧ ¬ NL g.C.edge g.r n u) (e : s.find u = s0.find u) :
    ¬ RUIn.Body (g.RUs s) n (g.seeds s n) (s.find u) := by
  intro b
  obtain ⟨w, nw, ew⟩ := body_sound h b
  by_cases lz : i + 1 ≤ g.lv u
  · have mu := h.st.A u hu lz
    have mw := h.min nw
    rw [← ew, e] at mw
    have c : g.Cmp (i + 1) w u := sccJ_trans mw.1 (sccJ_symm mu.1)
    have hc : g.Cmp (g.lv n + 1) w u := by
      have h2 : g.lv n = i := h.hl
      rw [h2]; exact c
    exact hun.2 (nl_class g.C g.r g.verts nw hc)
  · have e2 := h.st.B u hu (by omega)
    rw [e, e2] at ew
    have fw := h.find_nl nw
    rw [← ew] at fw
    exact hun.2 fw

/-- One vertex of phase 1 keeps the shape of the union-find. -/
theorem p1_step (h : g.P1Ctx i s0 s D n) {s' : SglSt} (v : g.VStep s s' n) :
    g.FindP i (fun a => D a ∨ a = n) s0 s' ∧ s'.cl = s0.cl := by
  refine ⟨?_, v.1.trans h.cl⟩
  intro u hu
  by_cases hs : ∃ m, g.seeds s n m
  · obtain ⟨hf, _, _⟩ := v.2.1 hs
    by_cases nu : u = n ∨ NL g.C.edge g.r n u
    · refine Or.inl ⟨n, Or.inr rfl, nu, ?_⟩
      rw [hf u]
      rcases nu with e | nl
      · rw [e, h.find_self]; simp
      · rw [if_pos (body_complete h nl)]
    · have nu1 : u ≠ n := fun e => nu (Or.inl e)
      have nu2 : ¬ NL g.C.edge g.r n u := fun e => nu (Or.inr e)
      rcases h.fp u hu with ⟨a, da, hv', e⟩ | ⟨hun, e⟩
      · refine Or.inl ⟨a, Or.inl da, hv', ?_⟩
        rw [hf u, if_neg (fun b => h.body_not_D da (e ▸ b)), e]
      · refine Or.inr ⟨?_, ?_⟩
        · intro a da
          rcases da with da | e'
          · exact hun a da
          · rw [e']; exact ⟨nu1, nu2⟩
        · rw [hf u, if_neg (h.body_false hu ⟨nu1, nu2⟩ e), e]
  · have hf := (v.2.2 hs).1
    by_cases nu : u = n
    · refine Or.inl ⟨n, Or.inr rfl, Or.inl nu, ?_⟩
      rw [hf, nu]; exact h.find_self
    · have nl : ¬ NL g.C.edge g.r n u := by
        intro nl
        obtain ⟨_, m, hm, _⟩ := nl
        exact hs ((hasSeed_iff h).2 ⟨m, hm⟩)
      rcases h.fp u hu with ⟨a, da, hv', e⟩ | ⟨hun, e⟩
      · exact Or.inl ⟨a, Or.inl da, hv', by rw [hf]; exact e⟩
      · refine Or.inr ⟨?_, by rw [hf]; exact e⟩
        intro a da
        rcases da with da | e'
        · exact hun a da
        · rw [e']; exact ⟨nu, nl⟩

/-! ### The level flag and the whole of phase 1 -/

/-- A cluster header: the preorder-least vertex of a level component, at level `i`, with a predecessor in
the component that it does not dominate. -/
def HeadTrig (i n : Nat) : Prop :=
  n ∈ g.verts ∧ g.lv n = i ∧ g.IsMin (g.Cmp i n) n ∧ ∃ m, g.C.edge m n ∧ g.Cmp i n m ∧ ¬ g.Dm n m

theorem min_anc {i n : Nat} (hm : g.IsMin (g.Cmp i n) n) : ∀ x, g.Cmp i n x → g.C.jungle.Anc n x :=
  sccJ_minpre_anc g.C rfl hm.1 hm.2

/-- Level-flag completeness at one vertex: a cluster header raises the flag when it is processed. -/
theorem trig_of_head (h : g.P1Ctx i s0 s D n) (ht : g.HeadTrig i n) : g.flagTrig s n := by
  obtain ⟨_, _, hmin, m, em, cm, ndm⟩ := ht
  have mm : m ∈ g.verts := g.predc m n em h.hn
  have ancAll := g.min_anc hmin
  have hl : g.lv n = i := h.hl
  refine ⟨m, em, ?_⟩
  rcases h.fp m mm with ⟨a, da, hv, e⟩ | ⟨hun, e⟩
  · obtain ⟨am, al⟩ := h.hD a da
    have na : n ≠ a := fun e' => h.hnD (e' ▸ da)
    have ca : g.Cmp i a m := by
      rcases hv with e' | nl
      · rw [e']; exact sccJ_refl (e' ▸ cm.2.1)
      · have := g.nl_cmp am mm nl
        rw [al] at this
        exact this
    have cna : g.Cmp i n a := sccJ_trans cm (sccJ_symm ca)
    rw [e]
    exact ⟨fun e' => na e'.symm,
      same_level_not_dom g.C g.r g.verts (g.anc n h.hn) (g.anc a am) na h.hn (hl.trans al.symm),
      ancAll a cna⟩
  · rw [e]
    by_cases lz : i + 1 ≤ g.lv m
    · have mm' := h.st.A m mm lz
      have cy : g.Cmp i m (s0.find m) := sccJ_mono (Nat.le_succ i) mm'.1
      have cny : g.Cmp i n (s0.find m) := sccJ_trans cm cy
      have lyy : i + 1 ≤ g.lv (s0.find m) := mm'.1.2.1
      refine ⟨?_, ?_, ancAll _ cny⟩
      · intro e'; rw [e'] at lyy; omega
      · intro dy
        have u := sccJ_uniform_dom (d := n) mm'.1 (show g.lv n < i + 1 by omega)
        exact ndm (u.2 dy)
    · have hm1 : g.lv m = i := by
        have := cm.2.1
        unfold GE at this
        have : g.lv m ≥ i := this
        omega
      rw [h.st.B m mm (by omega)]
      refine ⟨?_, ndm, ancAll _ cm⟩
      intro e'
      exact ndm (e' ▸ dom_refl g.r g.C.edge n)

theorem p1_run (hst : g.Start i s0) {s : SglSt} {ns : List Nat} {s' : SglSt} {fl : Prop}
    (hP : g.P1 s ns s' fl) : ∀ D : Nat → Prop, g.FindP i D s0 s → s.cl = s0.cl →
      (∀ a, D a → a ∈ g.verts ∧ g.lv a = i) → (∀ a ∈ ns, a ∈ g.verts ∧ g.lv a = i) → ns.Nodup →
      (∀ a ∈ ns, ¬ D a) →
      g.FindP i (fun a => D a ∨ a ∈ ns) s0 s' ∧ s'.cl = s0.cl ∧ (∀ a ∈ ns, g.HeadTrig i a → fl) := by
  induction hP with
  | nil s =>
    intro D fp cl _ _ _ _
    exact ⟨FindP.congr (fun a => by simp) fp, cl, fun a ha => by cases ha⟩
  | @cons s s1 s' n ns fl hv hP ih =>
    intro D fp cl hD hns nd hnD
    have nmem : n ∈ n :: ns := List.mem_cons_self
    have ctx : g.P1Ctx i s0 s D n :=
      ⟨hst, fp, cl, hD, (hns n nmem).1, (hns n nmem).2, hnD n nmem⟩
    obtain ⟨fp1, cl1⟩ := p1_step ctx hv
    have nd' := List.nodup_cons.mp nd
    obtain ⟨fp2, cl2, fl2⟩ := ih (fun a => D a ∨ a = n) fp1 cl1
      (fun a da => by
        rcases da with da | e
        · exact hD a da
        · rw [e]; exact hns n nmem)
      (fun a ha => hns a (List.mem_cons_of_mem n ha)) nd'.2
      (fun a ha => by
        intro da
        rcases da with da | e
        · exact hnD a (List.mem_cons_of_mem n ha) da
        · exact nd'.1 (e ▸ ha))
    refine ⟨FindP.congr (fun a => ?_) fp2, cl2, ?_⟩
    · constructor
      · rintro ((da | e) | ha)
        · exact Or.inl da
        · exact Or.inr (e ▸ nmem)
        · exact Or.inr (List.mem_cons_of_mem n ha)
      · rintro (da | ha)
        · exact Or.inl (Or.inl da)
        · rcases List.mem_cons.mp ha with e | ha
          · exact Or.inl (Or.inr e)
          · exact Or.inr ha
    · intro a ha ht
      rcases List.mem_cons.mp ha with e | ha
      · subst e
        exact Or.inr (trig_of_head ctx ht)
      · exact Or.inl (fl2 a ha ht)

/-! ### The SCC step and the level step -/

/-- The union-find representatives of the vertices of level `≥ i`: the nodes of the quotient graph. -/
@[expose] def Key (i : Nat) (s : SglSt) (y : Nat) : Prop := ∃ u ∈ g.verts, i ≤ g.lv u ∧ y = s.find u

/-- The quotient graph: `y'` is the representative of a predecessor of `y` (or of a listed cluster member). -/
@[expose] def Qe (i : Nat) (s : SglSt) (y y' : Nat) : Prop :=
  g.Key i s y ∧ y' ≠ y ∧ g.Key i s y' ∧
    ∃ z, (g.C.edge z y ∨ ∃ u, s.cl y u ∧ g.C.edge z u) ∧ y' = s.find z

/-- Strong connectivity of the quotient (the SCC subroutine is the cited black box: it returns this partition). -/
@[expose] def Cp (i : Nat) (s : SglSt) (y y' : Nat) : Prop :=
  Reach (g.Qe i s) y y' ∧ Reach (g.Qe i s) y' y

/-- The SCC step of a level: each component becomes one class, headed by its preorder-least class;
the other classes of a non-trivial component are listed and typed `IRREDUCIBLE`. -/
@[expose] def SccStep (i : Nat) (s s' : SglSt) : Prop :=
  s'.par = s.par ∧
  (∀ u, (g.Key i s (s.find u) →
      g.IsMin (fun w => g.Key i s w ∧ g.Cp i s (s.find u) w) (s'.find u)) ∧
    (¬ g.Key i s (s.find u) → s'.find u = s.find u)) ∧
  (∀ v, s'.typ v =
    if (∃ w, w ≠ v ∧ g.Key i s w ∧ g.Key i s v ∧ g.Cp i s v w) then 3 else s.typ v) ∧
  (∀ h u, s'.cl h u ↔
    if (g.Key i s h ∧ g.IsMin (fun w => g.Key i s w ∧ g.Cp i s h w) h ∧
        ∃ w, w ≠ h ∧ g.Key i s w ∧ g.Cp i s h w)
    then (u ≠ h ∧ g.Key i s u ∧ g.Cp i s h u) else s.cl h u)

/-- One level: phase 1 over the level-`i` vertices in some order, then the SCC step if the flag is set. -/
@[expose] def LevelStep (i : Nat) (s s' : SglSt) : Prop :=
  ∃ (ns : List Nat) (s1 : SglSt) (fl : Prop), ns.Nodup ∧
    (∀ a, a ∈ ns ↔ a ∈ g.verts ∧ g.lv a = i) ∧ g.P1 s ns s1 fl ∧
    (fl → g.SccStep i s1 s') ∧ (¬ fl → s' = s1)

/-- The state after phase 1 of level `i`. -/
structure PostP (i : Nat) (s0 s1 : SglSt) : Prop where
  st : g.Start i s0
  fp : g.FindP i (fun a => a ∈ g.verts ∧ g.lv a = i) s0 s1
  cl : s1.cl = s0.cl

variable {s1 : SglSt}

theorem PostP.cases (hP : g.PostP i s0 s1) {u : Nat} (hu : u ∈ g.verts) :
    (∃ a, a ∈ g.verts ∧ g.lv a = i ∧ (u = a ∨ NL g.C.edge g.r a u) ∧ s1.find u = a) ∨
    (i + 1 ≤ g.lv u ∧ (∀ a, a ∈ g.verts → g.lv a = i → u ≠ a ∧ ¬ NL g.C.edge g.r a u) ∧
      s1.find u = s0.find u) ∨
    (g.lv u < i ∧ s1.find u = u) := by
  rcases hP.fp u hu with ⟨a, da, hv, e⟩ | ⟨hun, e⟩
  · exact Or.inl ⟨a, da.1, da.2, hv, e⟩
  · have hun' : ∀ a, a ∈ g.verts → g.lv a = i → u ≠ a ∧ ¬ NL g.C.edge g.r a u :=
      fun a am al => hun a ⟨am, al⟩
    rcases Nat.lt_trichotomy (g.lv u) i with lt | eq | gt
    · exact Or.inr (Or.inr ⟨lt, by rw [e]; exact hP.st.B u hu (by omega)⟩)
    · exact absurd rfl (hun' u hu eq).1
    · exact Or.inr (Or.inl ⟨gt, hun', e⟩)

/-- A merged vertex is represented by its level-`i` header. -/
theorem PostP.merged (hP : g.PostP i s0 s1) {a u : Nat} (am : a ∈ g.verts) (al : g.lv a = i)
    (hu : u ∈ g.verts) (hv : u = a ∨ NL g.C.edge g.r a u) : s1.find u = a := by
  rcases hP.cases hu with ⟨a', am', al', hv', e⟩ | ⟨_, hun, _⟩ | ⟨lt, _⟩
  · rw [e]
    by_cases ea : a' = a
    · exact ea
    · exfalso
      rcases hv with h1 | h1 <;> rcases hv' with h2 | h2
      · exact ea (h2 ▸ h1)
      · have := nl_lv am' h2
        rw [h1] at this; omega
      · have := nl_lv am h1
        rw [h2] at this; omega
      · exact nl_disjoint g.C g.r g.verts g.anc am' am hu ea (al'.trans al.symm) h2 h1
  · exfalso
    have := hun a am al
    rcases hv with h1 | h1
    · exact this.1 h1
    · exact this.2 h1
  · exfalso
    rcases hv with h1 | h1
    · rw [h1] at lt; omega
    · have := nl_lv am h1; omega

theorem PostP.props (hP : g.PostP i s0 s1) {u : Nat} (hu : u ∈ g.verts) (hl : i ≤ g.lv u) :
    s1.find u ∈ g.verts ∧ i ≤ g.lv (s1.find u) ∧ g.Cmp i u (s1.find u) ∧
      g.prn (s1.find u) ≤ g.prn u := by
  rcases hP.cases hu with ⟨a, am, al, hv, e⟩ | ⟨gt, _, e⟩ | ⟨lt, _⟩
  · rw [e]
    refine ⟨am, by omega, ?_, ?_⟩
    · rcases hv with h1 | h1
      · rw [h1]; exact sccJ_refl (Nat.le_of_eq al.symm)
      · have := g.nl_cmp am hu h1
        rw [al] at this
        exact sccJ_symm this
    · rcases hv with h1 | h1
      · rw [h1]; exact Nat.le_refl _
      · exact g.anc_pre_le (dom_anc (g.anc u hu) (nl_dom h1))
  · rw [e]
    have mu := hP.st.A u hu gt
    exact ⟨g.cmp_mem hu mu.1, Nat.le_trans (Nat.le_succ i) mu.1.2.1,
      sccJ_mono (Nat.le_succ i) mu.1, mu.2 u (sccJ_refl mu.1.1)⟩
  · omega

theorem PostP.key_lv (hP : g.PostP i s0 s1) {y : Nat} (k : g.Key i s1 y) :
    y ∈ g.verts ∧ i ≤ g.lv y := by
  obtain ⟨u, hu, hl, e⟩ := k
  have := hP.props hu hl
  rw [e]; exact ⟨this.1, this.2.1⟩

/-- Every edge of `G_{≥ i}` is an edge of the quotient or lies inside a class. -/
theorem PostP.edge_q (hP : g.PostP i s0 s1) {z u : Nat} (hz : z ∈ g.verts) (hu : u ∈ g.verts)
    (hzl : i ≤ g.lv z) (hul : i ≤ g.lv u) (e : g.C.edge z u) :
    s1.find z = s1.find u ∨ g.Qe i s1 (s1.find u) (s1.find z) := by
  by_cases same : s1.find z = s1.find u
  · exact Or.inl same
  · refine Or.inr ⟨⟨u, hu, hul, rfl⟩, same, ⟨z, hz, hzl, rfl⟩, ?_⟩
    rcases hP.cases hu with ⟨a, am, al, hv, eu⟩ | ⟨gt, hun, eu⟩ | ⟨lt, _⟩
    · rcases hv with h1 | h1
      · exact ⟨z, Or.inl (by rw [eu, ← h1]; exact e), rfl⟩
      · exfalso
        rcases nl_pred_closed g.C g.r h1 e with c | c
        · exact same (by rw [hP.merged am al hz (Or.inl c), eu])
        · exact same (by rw [hP.merged am al hz (Or.inr c), eu])
    · have nc : ¬ g.Cmp (i + 1) u z := by
        intro c
        rcases hP.cases hz with ⟨a, am, al, hv, ez⟩ | ⟨_, _, ez⟩ | ⟨lt, _⟩
        · rcases hv with h1 | h1
          · have h3 : i + 1 ≤ g.lv z := c.2.1
            rw [h1] at h3; omega
          · have hc : g.Cmp (g.lv a + 1) z u := by rw [al]; exact sccJ_symm c
            exact (hun a am al).2 (nl_class g.C g.r g.verts h1 hc)
        · apply same
          rw [ez, eu]
          have m1 := hP.st.A z hz c.2.1
          have m2 := hP.st.A u hu gt
          exact g.isMin_unique m1 ⟨sccJ_trans (sccJ_symm c) m2.1, fun w hw => m2.2 w (sccJ_trans c hw)⟩
        · have h3 : i + 1 ≤ g.lv z := c.2.1
          omega
      have cov := hP.st.C u z hu gt e nc
      rw [eu]
      rcases cov with c | ⟨w, cw, ew⟩
      · exact ⟨z, Or.inl c, rfl⟩
      · exact ⟨z, Or.inr ⟨w, by rw [hP.cl]; exact cw, ew⟩, rfl⟩
    · omega

/-! ### The quotient components are the level components -/

theorem PostP.ge_of (hP : g.PostP i s0 s1) {z y' : Nat} (hz : z ∈ g.verts) (e : y' = s1.find z)
    (ky : i ≤ g.lv y') : i ≤ g.lv z := by
  rcases hP.cases hz with ⟨a, am, al, hv, ez⟩ | ⟨gt, _, _⟩ | ⟨lt, ez⟩
  · rcases hv with h1 | h1
    · rw [h1]; omega
    · have := nl_lv am h1; omega
  · omega
  · rw [e, ez] at ky; omega

theorem PostP.qe_real (hP : g.PostP i s0 s1) {y y' : Nat} (q : g.Qe i s1 y y') :
    Reach (inside g.C.edge (GE g.C.edge g.r g.verts i)) y' y := by
  obtain ⟨ky, _, ky', z, hz, ey⟩ := q
  obtain ⟨ym, yl⟩ := hP.key_lv ky
  obtain ⟨y'm, y'l⟩ := hP.key_lv ky'
  have zmem : z ∈ g.verts := by
    rcases hz with e | ⟨u, cu, e⟩
    · exact g.predc z y e ym
    · have cm := (hP.st.D y u (by rw [← hP.cl]; exact cu)).2
      exact g.predc z u e (g.cmp_mem ym cm)
  have zl : i ≤ g.lv z := hP.ge_of zmem ey y'l
  have pr := hP.props zmem zl
  have cz := pr.2.2.1
  rw [← ey] at cz
  have back : Reach (inside g.C.edge (GE g.C.edge g.r g.verts i)) y' z := cz.2.2.2
  have zge : GE g.C.edge g.r g.verts i z := zl
  rcases hz with e | ⟨u, cu, e⟩
  · exact reach_trans back (Reach.tail Reach.refl ⟨zge, yl, e⟩)
  · have cm := hP.st.D y u (by rw [← hP.cl]; exact cu)
    have cmi : g.Cmp i y u := sccJ_mono (Nat.le_trans (Nat.le_succ i) cm.1) cm.2
    exact reach_trans back (reach_trans (Reach.tail Reach.refl ⟨zge, cmi.2.1, e⟩) cmi.2.2.2)

theorem PostP.qreach_real (hP : g.PostP i s0 s1) {y y' : Nat} (p : Reach (g.Qe i s1) y y') :
    Reach (inside g.C.edge (GE g.C.edge g.r g.verts i)) y' y := by
  induction p with
  | refl => exact Reach.refl
  | @tail b c _ q ih => exact reach_trans (hP.qe_real q) ih

theorem PostP.qreach_of_reach (hP : g.PostP i s0 s1) {u v : Nat} (hu : u ∈ g.verts)
    (p : Reach (inside g.C.edge (GE g.C.edge g.r g.verts i)) u v) :
    Reach (g.Qe i s1) (s1.find v) (s1.find u) := by
  induction p with
  | refl => exact Reach.refl
  | @tail b c p' e ih =>
    have bm := g.mem_of_reach hu (reach_of_inside p')
    have cm := g.mem_of_edge bm e.2.2
    rcases hP.edge_q bm cm e.1 e.2.1 e.2.2 with eq | q
    · rw [← eq]; exact ih
    · exact reach_trans (Reach.tail Reach.refl q) ih

theorem PostP.cp_iff (hP : g.PostP i s0 s1) {u w : Nat} (hu : u ∈ g.verts) (hw : w ∈ g.verts)
    (hul : i ≤ g.lv u) (hwl : i ≤ g.lv w) :
    g.Cp i s1 (s1.find u) (s1.find w) ↔ g.Cmp i u w := by
  constructor
  · rintro ⟨p1, p2⟩
    have real1 := hP.qreach_real p1
    have real2 := hP.qreach_real p2
    have cu := (hP.props hu hul).2.2.1
    have cw := (hP.props hw hwl).2.2.1
    exact ⟨hul, hwl, reach_trans (reach_trans cu.2.2.1 real2) cw.2.2.2,
      reach_trans (reach_trans cw.2.2.1 real1) cu.2.2.2⟩
  · intro c
    exact ⟨hP.qreach_of_reach hw c.2.2.2, hP.qreach_of_reach hu c.2.2.1⟩

/-! ### Flag completeness -/

/-- A component with two distinct classes after phase 1 contains a level-`i` vertex. -/
theorem PostP.has_level (hP : g.PostP i s0 s1) {u w : Nat} (hu : u ∈ g.verts) (hw : w ∈ g.verts)
    (hul : i ≤ g.lv u) (hwl : i ≤ g.lv w) (c : g.Cmp i u w) (ne : s1.find u ≠ s1.find w) :
    ∃ n0, n0 ∈ g.verts ∧ g.lv n0 = i ∧ g.Cmp i u n0 := by
  by_cases hex : ∃ n0, n0 ∈ g.verts ∧ g.lv n0 = i ∧ g.Cmp i u n0
  · exact hex
  · exfalso
    have gt : ∀ x, g.Cmp i u x → i + 1 ≤ g.lv x := by
      intro x cx
      have xm := g.cmp_mem hu cx
      have h1 : i ≤ g.lv x := cx.2.1
      by_cases e : g.lv x = i
      · exact absurd ⟨x, xm, e, cx⟩ hex
      · omega
    have unm : ∀ x, x ∈ g.verts → g.Cmp i u x →
        (i + 1 ≤ g.lv x ∧ s1.find x = s0.find x) := by
      intro x xm cx
      rcases hP.cases xm with ⟨a, am, al, hv, e⟩ | ⟨gx, _, e⟩ | ⟨lt, _⟩
      · exfalso
        have ca : g.Cmp i a x := by
          rcases hv with h1 | h1
          · rw [h1]; exact sccJ_refl (Nat.le_of_eq al.symm)
          · have := g.nl_cmp am xm h1
            rw [al] at this
            exact this
        exact hex ⟨a, am, al, sccJ_trans cx (sccJ_symm ca)⟩
      · exact ⟨gx, e⟩
      · have := gt x cx; omega
    obtain ⟨gu, eu⟩ := unm u hu (sccJ_refl hul)
    obtain ⟨gw, ew⟩ := unm w hw c
    have inK : ∀ a b, inside g.C.edge (fun x => g.Cmp i u x) a b →
        inside g.C.edge (GE g.C.edge g.r g.verts (i + 1)) a b :=
      fun a b e => ⟨gt a e.1, gt b e.2.1, e.2.2⟩
    have p1 := reach_mono inK (sccJ_path_inside (r := g.r) (verts := g.verts) hul c.2.2.1 c.2.2.2)
    have c' : g.Cmp (i + 1) u w := ⟨gu, gw, p1, by
      have cu : g.Cmp i w u := sccJ_symm c
      have inK' : ∀ a b, inside g.C.edge (fun x => g.Cmp i w x) a b →
          inside g.C.edge (GE g.C.edge g.r g.verts (i + 1)) a b :=
        fun a b e => ⟨gt a (sccJ_trans c e.1), gt b (sccJ_trans c e.2.1), e.2.2⟩
      exact reach_mono inK' (sccJ_path_inside (r := g.r) (verts := g.verts) hwl cu.2.2.1 cu.2.2.2)⟩
    apply ne
    rw [eu, ew]
    have m1 := hP.st.A u hu gu
    have m2 := hP.st.A w hw gw
    exact g.isMin_unique m1 ⟨sccJ_trans c' m2.1, fun x hx => m2.2 x (sccJ_trans (sccJ_symm c') hx)⟩

/-- **Flag completeness.** A component with two distinct classes after phase 1 has a cluster header. -/
theorem PostP.split (hP : g.PostP i s0 s1) {u w : Nat} (hu : u ∈ g.verts) (hw : w ∈ g.verts)
    (hul : i ≤ g.lv u) (hwl : i ≤ g.lv w) (c : g.Cmp i u w) (ne : s1.find u ≠ s1.find w) :
    ∃ n, g.HeadTrig i n := by
  obtain ⟨n0, n0m, n0l, k0⟩ := hP.has_level hu hw hul hwl c ne
  -- a second level-`i` vertex of the component
  have two : ∃ x, x ∈ g.verts ∧ g.lv x = i ∧ g.Cmp i u x ∧ x ≠ n0 := by
    by_cases hone : ∃ x, x ∈ g.verts ∧ g.lv x = i ∧ g.Cmp i u x ∧ x ≠ n0
    · exact hone
    · exfalso
      have e0 : lev g.C.edge g.r g.verts n0 = i := n0l
      have top := sccJ_top g.C g.r g.verts g.nodup g.anc g.mem (n := n0) (v := u) n0m
        (by rw [e0]; exact k0)
        (fun x hx lx => by
          rw [e0] at hx
          have xm := g.cmp_mem hu hx
          by_cases e : x = n0
          · exact e
          · exact absurd ⟨x, xm, by rw [e0] at lx; exact lx, hx, e⟩ hone)
      have inTop : ∀ x, x ∈ g.verts → g.Cmp i u x → x = n0 ∨ NL g.C.edge g.r n0 x := by
        intro x xm cx
        have := (top x xm).1 (by rw [e0]; exact cx)
        exact this
      apply ne
      rw [hP.merged n0m n0l hu (inTop u hu (sccJ_refl hul)),
        hP.merged n0m n0l hw (inTop w hw c)]
  obtain ⟨x2, x2m, x2l, k2, x2ne⟩ := two
  -- the preorder-least vertex of the component
  obtain ⟨h, ⟨hm, hk⟩, hmin⟩ := exists_min g.prn (fun x => x ∈ g.verts ∧ g.Cmp i u x) (g.prn n0) n0
    ⟨n0m, k0⟩ rfl
  have hmin' : g.IsMin (g.Cmp i u) h :=
    ⟨hk, fun s hs => hmin s ⟨g.cmp_mem hu hs, hs⟩⟩
  have hl : g.lv h = i := g.min_level n0m k0 n0l hm hmin'
  have hmin2 : g.IsMin (g.Cmp i h) h :=
    ⟨sccJ_refl hk.2.1, fun s hs => hmin' |>.2 s (sccJ_trans hk hs)⟩
  -- another level-`i` vertex
  obtain ⟨n', n'm, n'l, kn', n'h⟩ : ∃ n', n' ∈ g.verts ∧ g.lv n' = i ∧ g.Cmp i u n' ∧ n' ≠ h := by
    by_cases e : n0 = h
    · exact ⟨x2, x2m, x2l, k2, fun e' => x2ne (e'.trans e.symm)⟩
    · exact ⟨n0, n0m, n0l, k0, e⟩
  refine ⟨h, hm, hl, hmin2, ?_⟩
  by_cases hm' : ∃ m, g.C.edge m h ∧ g.Cmp i h m ∧ ¬ g.Dm h m
  · exact hm'
  · exfalso
    have dom : ∀ m, g.C.edge m h → g.Cmp i h m → g.Dm h m := by
      intro m em cm
      by_cases d : g.Dm h m
      · exact d
      · exact absurd ⟨m, em, cm, d⟩ hm'
    have hn' : g.Cmp i h n' := sccJ_trans (sccJ_symm hk) kn'
    rcases reach_first_hit (P := GE g.C.edge g.r g.verts i) (h := h) hn'.2.1 n'h hn'.2.2.2 with q | ⟨m, q, em, pm, mh⟩
    · cases q with
      | refl => exact n'h rfl
      | tail _ hh => exact hh.2.1.2 rfl
    · have nm : g.Cmp i n' m := ⟨hn'.2.1, pm, reach_mono (fun _ _ e => ⟨e.1.1, e.2.1.1, e.2.2⟩) q,
        reach_trans (Reach.tail Reach.refl ⟨pm, hn'.1, em⟩) hn'.2.2.1⟩
      have cm : g.Cmp i h m := sccJ_trans hn' nm
      have nl : NL g.C.edge g.r h n' :=
        ⟨n'h, m, ⟨em, mh, dom m em cm⟩, reach_mono (fun _ _ e => ⟨e.1.2, e.2.1.2, e.2.2⟩) q⟩
      have := nl_lv hm nl
      omega

/-! ### The invariant at level `i` -/

theorem cp_symm {i : Nat} {s : SglSt} {y y' : Nat} (h : g.Cp i s y y') : g.Cp i s y' y := ⟨h.2, h.1⟩

theorem cp_trans {i : Nat} {s : SglSt} {y y' y'' : Nat} (a : g.Cp i s y y') (b : g.Cp i s y' y'') :
    g.Cp i s y y'' := ⟨reach_trans a.1 b.1, reach_trans b.2 a.2⟩

theorem cp_refl (i : Nat) (s : SglSt) (y : Nat) : g.Cp i s y y := ⟨Reach.refl, Reach.refl⟩

/-- Data of a level: phase 1 done, the flag is complete, and the SCC step (or nothing) follows. -/
structure FinP (i : Nat) (s0 s1 s' : SglSt) (fl : Prop) : Prop where
  post : g.PostP i s0 s1
  flag : ∀ n, g.HeadTrig i n → fl
  scc : fl → g.SccStep i s1 s'
  nofl : ¬ fl → s' = s1

variable {fl : Prop} {s' : SglSt}

theorem FinP.triv_of_nofl (F : g.FinP i s0 s1 s' fl) (nf : ¬ fl) {u w : Nat} (hu : u ∈ g.verts)
    (hw : w ∈ g.verts) (hul : i ≤ g.lv u) (hwl : i ≤ g.lv w) (c : g.Cmp i u w) :
    s1.find w = s1.find u := by
  by_cases e : s1.find u = s1.find w
  · exact e.symm
  · obtain ⟨n, hn⟩ := F.post.split hu hw hul hwl c e
    exact absurd (F.flag n hn) nf

/-- (A) The representative after the level is the preorder minimum of the level component. -/
theorem FinP.find_min (F : g.FinP i s0 s1 s' fl) {u : Nat} (hu : u ∈ g.verts) (hul : i ≤ g.lv u) :
    g.IsMin (g.Cmp i u) (s'.find u) := by
  by_cases hfl : fl
  · obtain ⟨_, hf, _, _⟩ := F.scc hfl
    have hm := (hf u).1 ⟨u, hu, hul, rfl⟩
    obtain ⟨⟨x, xm, xl, ex⟩, cpx⟩ := hm.1
    have cpx' : g.Cp i s1 (s1.find u) (s1.find x) := by rw [← ex]; exact cpx
    have cux : g.Cmp i u x := (F.post.cp_iff hu xm hul xl).1 cpx'
    have cum : g.Cmp i u (s'.find u) := by
      rw [ex]; exact sccJ_trans cux (F.post.props xm xl).2.2.1
    refine ⟨cum, fun w hw => ?_⟩
    have wm := g.cmp_mem hu hw
    have wl : i ≤ g.lv w := hw.2.1
    have key := hm.2 (s1.find w) ⟨⟨w, wm, wl, rfl⟩, (F.post.cp_iff hu wm hul wl).2 hw⟩
    exact Nat.le_trans key (F.post.props wm wl).2.2.2
  · rw [F.nofl hfl]
    refine ⟨(F.post.props hu hul).2.2.1, fun w hw => ?_⟩
    have wm := g.cmp_mem hu hw
    have wl : i ≤ g.lv w := hw.2.1
    have e := F.triv_of_nofl hfl hu wm hul wl hw
    have := (F.post.props wm wl).2.2.2
    rw [e] at this
    exact this

/-- (B) Vertices of level below `i` are untouched. -/
theorem FinP.find_low (F : g.FinP i s0 s1 s' fl) {u : Nat} (hu : u ∈ g.verts) (lt : g.lv u < i) :
    s'.find u = u := by
  have p : s1.find u = u := by
    rcases F.post.cases hu with ⟨a, am, al, hv, e⟩ | ⟨gt, _, _⟩ | ⟨_, e⟩
    · exfalso
      rcases hv with h1 | h1
      · rw [h1] at lt; omega
      · have := nl_lv am h1; omega
    · omega
    · exact e
  by_cases hfl : fl
  · obtain ⟨_, hf, _, _⟩ := F.scc hfl
    have nk : ¬ g.Key i s1 (s1.find u) := by
      intro k
      have := (F.post.key_lv k).2
      rw [p] at this; omega
    rw [(hf u).2 nk, p]
  · rw [F.nofl hfl, p]

/-- (C) Edges entering a component land on its representative or a listed cluster member. -/
theorem FinP.cov (F : g.FinP i s0 s1 s' fl) {u z : Nat} (hu : u ∈ g.verts) (hul : i ≤ g.lv u)
    (e : g.C.edge z u) (nc : ¬ g.Cmp i u z) :
    g.C.edge z (s'.find u) ∨ ∃ w, s'.cl (s'.find u) w ∧ g.C.edge z w := by
  have zm : z ∈ g.verts := g.predc z u e hu
  by_cases triv : ∀ w, w ∈ g.verts → i ≤ g.lv w → g.Cmp i u w → s1.find w = s1.find u
  · have T1 : s'.find u = s1.find u ∧ ∀ v, s'.cl (s1.find u) v ↔ s1.cl (s1.find u) v := by
      by_cases hfl : fl
      · obtain ⟨_, hf, _, hcl⟩ := F.scc hfl
        have hm := (hf u).1 ⟨u, hu, hul, rfl⟩
        refine ⟨?_, fun v => ?_⟩
        · obtain ⟨⟨x, xm, xl, ex⟩, cpx⟩ := hm.1
          have cpx' : g.Cp i s1 (s1.find u) (s1.find x) := by rw [← ex]; exact cpx
          rw [ex]
          exact triv x xm xl ((F.post.cp_iff hu xm hul xl).1 cpx')
        · have ncond : ¬ (g.Key i s1 (s1.find u) ∧
              g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 (s1.find u) w) (s1.find u) ∧
              ∃ w, w ≠ s1.find u ∧ g.Key i s1 w ∧ g.Cp i s1 (s1.find u) w) := by
            rintro ⟨_, _, w, wne, ⟨x, xm, xl, ex⟩, cpw⟩
            have cpw' : g.Cp i s1 (s1.find u) (s1.find x) := by rw [← ex]; exact cpw
            exact wne (by rw [ex]; exact triv x xm xl ((F.post.cp_iff hu xm hul xl).1 cpw'))
          rw [hcl, if_neg ncond]
      · rw [F.nofl hfl]; exact ⟨rfl, fun _ => Iff.rfl⟩
    rcases F.post.cases hu with ⟨a, am, al, hv, ea⟩ | ⟨gt, hun, ey⟩ | ⟨lt, _⟩
    · rcases hv with h1 | h1
      · left; rw [T1.1, ea, ← h1]; exact e
      · exfalso
        apply nc
        have cau : g.Cmp i a u := by
          have := g.nl_cmp am hu h1
          rw [al] at this
          exact this
        rcases nl_pred_closed g.C g.r h1 e with c | c
        · rw [c]; exact sccJ_symm cau
        · have caz : g.Cmp i a z := by
            have := g.nl_cmp am zm c
            rw [al] at this
            exact this
          exact sccJ_trans (sccJ_symm cau) caz
    · have nc' : ¬ g.Cmp (i + 1) u z := fun c => nc (sccJ_mono (Nat.le_succ i) c)
      have cov := F.post.st.C u z hu gt e nc'
      rcases cov with c | ⟨w, cw, ew⟩
      · exact Or.inl (by rw [T1.1, ey]; exact c)
      · refine Or.inr ⟨w, ?_, ew⟩
        have key : s'.cl (s1.find u) w := (T1.2 w).2 (by rw [F.post.cl, ey]; exact cw)
        rw [T1.1]; exact key
    · omega
  · have ex : ∃ x, x ∈ g.verts ∧ i ≤ g.lv x ∧ g.Cmp i u x ∧ s1.find x ≠ s1.find u := by
      by_cases ex : ∃ x, x ∈ g.verts ∧ i ≤ g.lv x ∧ g.Cmp i u x ∧ s1.find x ≠ s1.find u
      · exact ex
      · exfalso
        apply triv
        intro w wm wl cw
        by_cases e' : s1.find w = s1.find u
        · exact e'
        · exact absurd ⟨w, wm, wl, cw, e'⟩ ex
    obtain ⟨x, xm, xl, cx, xne⟩ := ex
    obtain ⟨n, hn⟩ := F.post.split hu xm hul xl cx (fun e' => xne e'.symm)
    have hfl : fl := F.flag n hn
    obtain ⟨_, hf, _, hcl⟩ := F.scc hfl
    obtain ⟨n0, n0m, n0l, k0⟩ := F.post.has_level hu xm hul xl cx (fun e' => xne e'.symm)
    have lu : g.lv u = i := g.entry_level_vertex n0m k0 n0l hu (sccJ_refl hul) e nc
    have fu : s1.find u = u := F.post.merged hu lu hu (Or.inl rfl)
    have hk : g.Key i s1 u := ⟨u, hu, hul, fu.symm⟩
    have hm := (hf u).1 (by rw [fu]; exact hk)
    rw [fu] at hm
    have hkh : g.Key i s1 (s'.find u) := hm.1.1
    have hcu : g.Cp i s1 u (s'.find u) := hm.1.2
    have cx' : g.Cp i s1 u (s1.find x) := by
      have := (F.post.cp_iff hu xm hul xl).2 cx
      rw [fu] at this; exact this
    have cond : g.Key i s1 (s'.find u) ∧
        g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 (s'.find u) w) (s'.find u) ∧
        ∃ w, w ≠ s'.find u ∧ g.Key i s1 w ∧ g.Cp i s1 (s'.find u) w := by
      refine ⟨hkh, ⟨⟨hkh, g.cp_refl i s1 _⟩, fun w hw => hm.2 w ⟨hw.1, g.cp_trans hcu hw.2⟩⟩, ?_⟩
      by_cases hu' : s'.find u = u
      · refine ⟨s1.find x, fun e' => xne (by rw [fu]; rw [hu'] at e'; exact e'), ⟨x, xm, xl, rfl⟩, ?_⟩
        rw [hu']; exact cx'
      · exact ⟨u, fun e' => hu' e'.symm, hk, g.cp_symm hcu⟩
    have cl' : ∀ v, s'.cl (s'.find u) v ↔ (v ≠ s'.find u ∧ g.Key i s1 v ∧ g.Cp i s1 (s'.find u) v) := by
      intro v
      rw [hcl, if_pos cond]
    by_cases uh : u = s'.find u
    · left; rw [← uh]; exact e
    · right
      exact ⟨u, (cl' u).2 ⟨uh, hk, g.cp_symm hcu⟩, e⟩

/-- (D) Every cluster list entry lies in the level component of its header. -/
theorem FinP.cl_inv (F : g.FinP i s0 s1 s' fl) {y w : Nat} (hw : s'.cl y w) :
    i ≤ g.lv y ∧ g.Cmp (g.lv y) y w := by
  have old : s1.cl y w → i ≤ g.lv y ∧ g.Cmp (g.lv y) y w := by
    intro h
    have := F.post.st.D y w (by rw [← F.post.cl]; exact h)
    exact ⟨Nat.le_trans (Nat.le_succ i) this.1, this.2⟩
  by_cases hfl : fl
  · obtain ⟨_, _, _, hcl⟩ := F.scc hfl
    have h1 := (hcl y w).1 hw
    by_cases cond : g.Key i s1 y ∧ g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 y w) y ∧
        ∃ w, w ≠ y ∧ g.Key i s1 w ∧ g.Cp i s1 y w
    · rw [if_pos cond] at h1
      obtain ⟨wy, kw, cpw⟩ := h1
      obtain ⟨ky, hmin, _⟩ := cond
      obtain ⟨xy, xym, xyl, exy⟩ := ky
      obtain ⟨xw, xwm, xwl, exw⟩ := kw
      have cpw' : g.Cp i s1 (s1.find xy) (s1.find xw) := by rw [← exy, ← exw]; exact cpw
      have cxx : g.Cmp i xy xw := (F.post.cp_iff xym xwm xyl xwl).1 cpw'
      have cyy : g.Cmp i xy y := by
        rw [exy]; exact (F.post.props xym xyl).2.2.1
      obtain ⟨n0, n0m, n0l, k0⟩ := F.post.has_level xym xwm xyl xwl cxx
        (fun e' => wy (by rw [exw, ← e', ← exy]))
      have ymem : y ∈ g.verts := (F.post.key_lv ⟨xy, xym, xyl, exy⟩).1
      have ymin : g.IsMin (g.Cmp i xy) y := by
        refine ⟨cyy, fun x' hx' => ?_⟩
        have x'm := g.cmp_mem xym hx'
        have x'l : i ≤ g.lv x' := hx'.2.1
        have cp : g.Cp i s1 y (s1.find x') := by
          rw [exy]; exact (F.post.cp_iff xym x'm xyl x'l).2 hx'
        have := hmin.2 (s1.find x') ⟨⟨x', x'm, x'l, rfl⟩, cp⟩
        exact Nat.le_trans this (F.post.props x'm x'l).2.2.2
      have hl : g.lv y = i := g.min_level n0m k0 n0l ymem ymin
      have yl : i ≤ g.lv y := (F.post.key_lv ⟨xy, xym, xyl, exy⟩).2
      refine ⟨yl, ?_⟩
      rw [hl]
      have wm : w ∈ g.verts := (F.post.key_lv ⟨xw, xwm, xwl, exw⟩).1
      have wl : i ≤ g.lv w := (F.post.key_lv ⟨xw, xwm, xwl, exw⟩).2
      exact ⟨yl, wl, F.post.qreach_real cpw.2, F.post.qreach_real cpw.1⟩
    · rw [if_neg cond] at h1
      exact old h1
  · rw [F.nofl hfl] at hw
    exact old hw

/-! ### One level, and the whole run -/

theorem level_inv (hst : g.Start i s0) (ls : g.LevelStep i s0 s') : g.Inv i s' := by
  obtain ⟨ns, s1, fl, nd, hmem, hP1, hscc, hno⟩ := ls
  have fp0 : g.FindP i (fun _ => False) s0 s0 := fun u _ => Or.inr ⟨fun a da => da.elim, rfl⟩
  obtain ⟨fp, cl, flg⟩ := p1_run hst hP1 (fun _ => False) fp0 rfl (fun a da => da.elim)
    (fun a ha => (hmem a).1 ha) nd (fun a _ h => h)
  have post : g.PostP i s0 s1 :=
    ⟨hst, FindP.congr (fun a => ⟨fun h => h.elim (fun f => f.elim) (fun ha => (hmem a).1 ha),
      fun h => Or.inr ((hmem a).2 h)⟩) fp, cl⟩
  have F : g.FinP i s0 s1 s' fl :=
    ⟨post, fun n hn => flg n ((hmem n).2 ⟨hn.1, hn.2.1⟩) hn, hscc, hno⟩
  exact ⟨fun u hu hl => F.find_min hu hl, fun u hu hl => F.find_low hu hl,
    fun u z hu hl e nc => F.cov hu hl e nc, fun y w h => F.cl_inv h⟩

/-- The loop over levels `k - 1, …, 0` (deepest first). -/
@[expose] def RunDown : Nat → SglSt → SglSt → Prop
  | 0, s, s' => s' = s
  | k + 1, s, s'' => ∃ s', g.LevelStep k s s' ∧ RunDown k s' s''

theorem run_inv : ∀ k (s s' : SglSt), g.Inv k s → g.RunDown k s s' → g.Inv 0 s' := by
  intro k
  induction k with
  | zero => intro s s' h e; rw [RunDown] at e; rw [e]; exact h
  | succ k ih =>
    intro s s'' h rd
    obtain ⟨s1, ls, rd'⟩ := rd
    exact ih s1 s'' (level_inv h ls) rd'

/-- The initial arrays: identity union-find, no clusters, no parents, all `NONHEADER`. -/
@[expose] def sInit : SglSt := ⟨fun x => x, fun _ _ => False, fun _ => none, fun _ => 0⟩

theorem inv_init (L : Nat) (hL : ∀ u ∈ g.verts, g.lv u < L) : g.Inv L sInit :=
  ⟨fun u hu h => absurd (hL u hu) (by omega), fun _ _ _ => rfl,
    fun u _ hu h => absurd (hL u hu) (by omega), fun _ _ h => h.elim⟩

/-- **Union-find correctness.** After the run, every vertex's representative is the preorder minimum of its
strongly connected component of the whole graph. -/
theorem sgl_find_correct (L : Nat) (hL : ∀ u ∈ g.verts, g.lv u < L) {s : SglSt}
    (rd : g.RunDown L sInit s) {u : Nat} (hu : u ∈ g.verts) :
    g.IsMin (g.Cmp 0 u) (s.find u) :=
  (run_inv L _ _ (inv_init L hL) rd).A u hu (Nat.zero_le _)

/-! ### Parents -/

/-- The closed-form parent: `n` is the header of the smallest natural loop whose class-representative `v` is. -/
@[expose] def SpecPar (n v : Nat) : Prop :=
  NL g.C.edge g.r n v ∧ g.IsMin (g.Cmp (g.lv n + 1) v) v

theorem specPar_mem {n x : Nat} (hx : x ∈ g.verts) (h : g.SpecPar n x) : n ∈ g.verts := by
  obtain ⟨_, m, ⟨em, _, _⟩, p⟩ := h.1
  exact g.mem_of_edge (g.mem_of_reach hx (reach_of_inside p)) em

theorem specPar_lt {n n' x : Nat} (hn : n ∈ g.verts) (hn' : n' ∈ g.verts) (hx : x ∈ g.verts)
    (a : g.SpecPar n x) (b : g.SpecPar n' x) (h : g.C.jungle.Anc n n') (ne : n ≠ n') : False := by
  have ax' : g.C.jungle.Anc n' x := dom_anc (g.anc x hx) (nl_dom b.1)
  have dn : g.Dm n n' := dom_of_anc_dom h ax' (nl_dom a.1)
  have lt := lev_lt g.C g.r g.verts (g.anc n hn) (g.anc n' hn') ne dn hn
  have c1 : g.Cmp (g.lv n') n' x := g.nl_cmp hn' hx b.1
  have lt' : g.lv n + 1 ≤ g.lv n' := lt
  have c2 : g.Cmp (g.lv n + 1) n' x := sccJ_mono lt' c1
  have p1 : g.prn x ≤ g.prn n' := a.2.2 n' (sccJ_symm c2)
  have p2 : g.prn n' ≤ g.prn x := g.anc_pre_le ax'
  have e : g.C.jungle.pre (some n') = g.C.jungle.pre (some x) := Nat.le_antisymm p2 p1
  exact b.1.1 (Option.some.inj (g.C.jungle.pre_injective _ _ e)).symm

theorem specPar_unique {n n' x : Nat} (hx : x ∈ g.verts) (a : g.SpecPar n x) (b : g.SpecPar n' x) :
    n = n' := by
  have hn := specPar_mem hx a
  have hn' := specPar_mem hx b
  by_cases e : n = n'
  · exact e
  · exfalso
    rcases anc_comparable_nat g.C.jungle (dom_anc (g.anc x hx) (nl_dom a.1))
      (dom_anc (g.anc x hx) (nl_dom b.1)) with h | h
    · exact specPar_lt hn hn' hx a b h e
    · exact specPar_lt hn' hn hx b a h (fun e' => e e'.symm)

theorem body_specPar (h : g.P1Ctx i s0 s D n) {x : Nat} (hx : x ∈ g.verts) :
    RUIn.Body (g.RUs s) n (g.seeds s n) x ↔ g.SpecPar n x := by
  rw [body_iff h]
  have hl : g.lv n = i := h.hl
  constructor
  · rintro ⟨v, nv, rfl⟩
    refine ⟨h.find_nl nv, ?_⟩
    have m := h.min nv
    have set_eq : ∀ w, g.Cmp (i + 1) (s.find v) w ↔ g.Cmp (i + 1) v w := fun w =>
      ⟨fun c => sccJ_trans m.1 c, fun c => sccJ_trans (sccJ_symm m.1) c⟩
    rw [hl]
    exact ⟨sccJ_refl m.1.2.1, fun w hw => m.2 w ((set_eq w).1 hw)⟩
  · rintro ⟨nl, hmin⟩
    refine ⟨x, nl, ?_⟩
    have m1 := h.st.A x hx (h.gt nl)
    rw [hl] at hmin
    have := g.isMin_unique m1 hmin
    rw [h.find_eq nl, this]

theorem p1_step_par (h : g.P1Ctx i s0 s D n)
    (hpar : ∀ v ∈ g.verts, ∀ n', s.par v = some n' ↔ g.SpecPar n' v ∧ (i + 1 ≤ g.lv n' ∨ D n'))
    {s' : SglSt} (v : g.VStep s s' n) :
    ∀ x ∈ g.verts, ∀ n', s'.par x = some n' ↔
      g.SpecPar n' x ∧ (i + 1 ≤ g.lv n' ∨ (D n' ∨ n' = n)) := by
  intro x hx n'
  by_cases hs : ∃ m, g.seeds s n m
  · obtain ⟨_, hp, _⟩ := v.2.1 hs
    by_cases sp : g.SpecPar n x
    · rw [hp x, if_pos ((body_specPar h hx).2 sp)]
      constructor
      · intro e
        have := Option.some.inj e
        exact ⟨this ▸ sp, Or.inr (Or.inr this.symm)⟩
      · rintro ⟨b, _⟩
        rw [specPar_unique hx sp b]
    · rw [hp x, if_neg (fun b => sp ((body_specPar h hx).1 b))]
      rw [hpar x hx n']
      constructor
      · rintro ⟨b, c⟩
        exact ⟨b, c.elim Or.inl (fun d => Or.inr (Or.inl d))⟩
      · rintro ⟨b, c⟩
        refine ⟨b, ?_⟩
        rcases c with c | c | c
        · exact Or.inl c
        · exact Or.inr c
        · exact absurd (c ▸ b) sp
  · obtain ⟨_, hp, _⟩ := v.2.2 hs
    have nosp : ¬ g.SpecPar n x := by
      intro sp
      obtain ⟨_, m, hm, _⟩ := sp.1
      exact hs ((hasSeed_iff h).2 ⟨m, hm⟩)
    rw [hp, hpar x hx n']
    constructor
    · rintro ⟨b, c⟩
      exact ⟨b, c.elim Or.inl (fun d => Or.inr (Or.inl d))⟩
    · rintro ⟨b, c⟩
      refine ⟨b, ?_⟩
      rcases c with c | c | c
      · exact Or.inl c
      · exact Or.inr c
      · exact absurd (c ▸ b) nosp

/-! ### Closed forms of clusters and types -/

/-- `u` is a class representative after phase 1 of level `j`: a level-`j` vertex, or the least vertex of its
level-`(j+1)` component that no level-`j` natural loop contains. -/
@[expose] def Post1Rep (j u : Nat) : Prop :=
  g.lv u = j ∨ (j < g.lv u ∧ g.IsMin (g.Cmp (j + 1) u) u ∧
    ∀ a, a ∈ g.verts → g.lv a = j → ¬ NL g.C.edge g.r a u)

/-- The cluster list of the header `h`: the representatives, after phase 1 of the level of `h`, of the
other members of its level component (which contains a second level vertex). -/
@[expose] def SpecCl (h u : Nat) : Prop :=
  h ∈ g.verts ∧ g.IsMin (g.Cmp (g.lv h) h) h ∧ u ≠ h ∧ g.Cmp (g.lv h) h u ∧ g.Post1Rep (g.lv h) u ∧
    ∃ a, a ∈ g.verts ∧ g.lv a = g.lv h ∧ a ≠ h ∧ g.Cmp (g.lv h) h a

/-- `v` is the header or a listed member of a cluster of level at least `j`. -/
@[expose] def IrrMem (j v : Nat) : Prop := ∃ h u, j ≤ g.lv h ∧ g.SpecCl h u ∧ (v = h ∨ v = u)

/-- The type of a vertex outside every cluster: `REDUCIBLE` with a back-J source, `SELF` with a self loop. -/
@[expose] noncomputable def BaseT (v : Nat) : Nat :=
  if (∃ z, bj g.C.edge g.r v z) then 2 else if g.C.edge v v then 1 else 0

theorem IrrMem.le {j v : Nat} (h : g.IrrMem j v) : j ≤ g.lv v := by
  obtain ⟨h', u, hle, sp, hv⟩ := h
  rcases hv with e | e
  · rw [e]; exact hle
  · rw [e]
    rcases sp.2.2.2.2.1 with e' | ⟨lt, _⟩
    · omega
    · omega

theorem irrMem_succ (i v : Nat) : g.IrrMem i v ↔
    g.IrrMem (i + 1) v ∨ ∃ h u, g.lv h = i ∧ g.SpecCl h u ∧ (v = h ∨ v = u) := by
  constructor
  · rintro ⟨h, u, hle, sp, hv⟩
    by_cases e : g.lv h = i
    · exact Or.inr ⟨h, u, e, sp, hv⟩
    · exact Or.inl ⟨h, u, by omega, sp, hv⟩
  · rintro (⟨h, u, hle, sp, hv⟩ | ⟨h, u, e, sp, hv⟩)
    · exact ⟨h, u, by omega, sp, hv⟩
    · exact ⟨h, u, by omega, sp, hv⟩

/-- The type selector: `IRREDUCIBLE` if `m`, else `base` if `c`, else `NONHEADER`. -/
noncomputable def tsel (m c : Prop) (base : Nat) : Nat := if m then 3 else if c then base else 0

theorem tsel_m {m : Prop} (h : m) (c : Prop) (b : Nat) : tsel m c b = 3 := by
  unfold tsel; rw [if_pos h]

theorem tsel_c {m c : Prop} (hm : ¬ m) (hc : c) (b : Nat) : tsel m c b = b := by
  unfold tsel; rw [if_neg hm, if_pos hc]

theorem tsel_0 {m c : Prop} (hm : ¬ m) (hc : ¬ c) (b : Nat) : tsel m c b = 0 := by
  unfold tsel; rw [if_neg hm, if_neg hc]

theorem tsel_congr {m m' c c' : Prop} (em : m ↔ m') (ec : c ↔ c') (b : Nat) :
    tsel m c b = tsel m' c' b := by
  rw [propext em, propext ec]

/-! ### Parents and types through phase 1 -/

/-- Parent array during phase 1 of level `i`, after the level-`i` vertices of `D`. -/
def ParD (i : Nat) (D : Nat → Prop) (s : SglSt) : Prop :=
  ∀ x ∈ g.verts, ∀ n', s.par x = some n' ↔ g.SpecPar n' x ∧ (i + 1 ≤ g.lv n' ∨ D n')

/-- Type array during phase 1 of level `i`, after the level-`i` vertices of `D`. -/
def TypD (i : Nat) (D : Nat → Prop) (s : SglSt) : Prop :=
  ∀ v ∈ g.verts, s.typ v = tsel (g.IrrMem (i + 1) v) (i + 1 ≤ g.lv v ∨ D v) (g.BaseT v)

theorem ParD.congr {D D' : Nat → Prop} (hD : ∀ a, D a ↔ D' a) (h : g.ParD i D s) : g.ParD i D' s := by
  intro x hx n'
  rw [h x hx n']
  exact and_congr Iff.rfl (or_congr Iff.rfl (hD n'))

theorem TypD.congr {D D' : Nat → Prop} (hD : ∀ a, D a ↔ D' a) (h : g.TypD i D s) : g.TypD i D' s := by
  intro v hv
  rw [h v hv]
  exact tsel_congr Iff.rfl (or_congr Iff.rfl (hD v)) _

theorem self_find_iff (h : g.P1Ctx i s0 s D n) :
    (∃ z, g.C.edge z n ∧ s.find z = n) ↔ g.C.edge n n := by
  constructor
  · rintro ⟨z, ez, fz⟩
    have zm := g.predc z n ez h.hn
    rcases h.fp z zm with ⟨a, da, _, e⟩ | ⟨_, e⟩
    · have an : a = n := e.symm.trans fz
      exact absurd (an ▸ da) h.hnD
    · by_cases lz : i + 1 ≤ g.lv z
      · exfalso
        have m := h.st.A z zm lz
        rw [← e, fz] at m
        have h1 : i + 1 ≤ g.lv n := m.1.2.1
        have h2 : g.lv n = i := h.hl
        omega
      · have hb := h.st.B z zm (by omega)
        have zn : z = n := hb.symm.trans (e.symm.trans fz)
        rw [zn] at ez
        exact ez
  · intro e
    exact ⟨n, e, h.find_self⟩

theorem p1_step_typ (h : g.P1Ctx i s0 s D n) (ht : g.TypD i D s) {s' : SglSt} (v : g.VStep s s' n) :
    g.TypD i (fun a => D a ∨ a = n) s' := by
  have nirr : ¬ g.IrrMem (i + 1) n := by
    intro m
    have h1 := m.le
    have h2 : g.lv n = i := h.hl
    omega
  have tn : s.typ n = 0 := by
    rw [ht n h.hn]
    refine tsel_0 nirr ?_ _
    rintro (a | a)
    · have h2 : g.lv n = i := h.hl
      omega
    · exact h.hnD a
  intro x hx
  have far : x ≠ n → s.typ x =
      tsel (g.IrrMem (i + 1) x) (i + 1 ≤ g.lv x ∨ (D x ∨ x = n)) (g.BaseT x) := by
    intro e
    rw [ht x hx]
    exact tsel_congr Iff.rfl (or_congr Iff.rfl ⟨Or.inl, fun d => d.elim id (fun e' => absurd e' e)⟩) _
  have near : x = n →
      tsel (g.IrrMem (i + 1) x) (i + 1 ≤ g.lv x ∨ (D x ∨ x = n)) (g.BaseT x) = g.BaseT n := by
    intro e
    rw [e]
    exact tsel_c nirr (Or.inr (Or.inr rfl)) _
  by_cases hs : ∃ m, g.seeds s n m
  · obtain ⟨_, _, hty⟩ := v.2.1 hs
    have hb : ∃ z, bj g.C.edge g.r n z := (hasSeed_iff h).1 hs
    have b2 : g.BaseT n = 2 := by unfold BaseT; rw [if_pos hb]
    rw [hty]
    simp only [updN]
    by_cases e : x = n
    · rw [if_pos e]
      exact ((near e).trans b2).symm
    · rw [if_neg e]; exact far e
  · obtain ⟨_, _, hty⟩ := v.2.2 hs
    have hb : ¬ ∃ z, bj g.C.edge g.r n z := fun b => hs ((hasSeed_iff h).2 b)
    rw [hty]
    simp only [updN]
    by_cases e : x = n
    · rw [if_pos e]
      refine Eq.trans ?_ (near e).symm
      unfold BaseT
      rw [if_neg hb]
      by_cases hsf : ∃ z, g.C.edge z n ∧ s.find z = n
      · rw [if_pos hsf, if_pos ((self_find_iff h).1 hsf)]
      · rw [if_neg hsf, tn, if_neg (fun e' => hsf ((self_find_iff h).2 e'))]
    · rw [if_neg e]; exact far e

theorem p1_run_pt (hst : g.Start i s0) {s : SglSt} {ns : List Nat} {s' : SglSt} {fl : Prop}
    (hP : g.P1 s ns s' fl) : ∀ D : Nat → Prop, g.FindP i D s0 s → s.cl = s0.cl →
      (∀ a, D a → a ∈ g.verts ∧ g.lv a = i) → (∀ a ∈ ns, a ∈ g.verts ∧ g.lv a = i) → ns.Nodup →
      (∀ a ∈ ns, ¬ D a) → g.ParD i D s → g.TypD i D s →
      g.ParD i (fun a => D a ∨ a ∈ ns) s' ∧ g.TypD i (fun a => D a ∨ a ∈ ns) s' := by
  induction hP with
  | nil s =>
    intro D _ _ _ _ _ _ hp ht
    exact ⟨ParD.congr (fun a => by simp) hp, TypD.congr (fun a => by simp) ht⟩
  | @cons s s1 s' n ns fl hv hP ih =>
    intro D fp cl hD hns nd hnD hp ht
    have nmem : n ∈ n :: ns := List.mem_cons_self
    have ctx : g.P1Ctx i s0 s D n :=
      ⟨hst, fp, cl, hD, (hns n nmem).1, (hns n nmem).2, hnD n nmem⟩
    obtain ⟨fp1, cl1⟩ := p1_step ctx hv
    have nd' := List.nodup_cons.mp nd
    obtain ⟨p2, t2⟩ := ih (fun a => D a ∨ a = n) fp1 cl1
      (fun a da => by
        rcases da with da | e
        · exact hD a da
        · rw [e]; exact hns n nmem)
      (fun a ha => hns a (List.mem_cons_of_mem n ha)) nd'.2
      (fun a ha => by
        intro da
        rcases da with da | e
        · exact hnD a (List.mem_cons_of_mem n ha) da
        · exact nd'.1 (e ▸ ha))
      (p1_step_par ctx hp hv) (p1_step_typ ctx ht hv)
    have eqv : ∀ a, ((D a ∨ a = n) ∨ a ∈ ns) ↔ (D a ∨ a ∈ n :: ns) := by
      intro a
      constructor
      · rintro ((da | e) | ha)
        · exact Or.inl da
        · exact Or.inr (e ▸ nmem)
        · exact Or.inr (List.mem_cons_of_mem n ha)
      · rintro (da | ha)
        · exact Or.inl (Or.inl da)
        · rcases List.mem_cons.mp ha with e | ha
          · exact Or.inl (Or.inr e)
          · exact Or.inr ha
    exact ⟨ParD.congr eqv p2, TypD.congr eqv t2⟩

/-! ### Representatives and clusters after phase 1 -/

theorem PostP.two_level (hP : g.PostP i s0 s1) {u w : Nat} (hu : u ∈ g.verts) (hw : w ∈ g.verts)
    (hul : i ≤ g.lv u) (hwl : i ≤ g.lv w) (c : g.Cmp i u w) (ne : s1.find u ≠ s1.find w)
    {n0 : Nat} (n0m : n0 ∈ g.verts) (n0l : g.lv n0 = i) (k0 : g.Cmp i u n0) :
    ∃ x, x ∈ g.verts ∧ g.lv x = i ∧ g.Cmp i u x ∧ x ≠ n0 := by
  by_cases hone : ∃ x, x ∈ g.verts ∧ g.lv x = i ∧ g.Cmp i u x ∧ x ≠ n0
  · exact hone
  · exfalso
    have e0 : lev g.C.edge g.r g.verts n0 = i := n0l
    have top := sccJ_top g.C g.r g.verts g.nodup g.anc g.mem (n := n0) (v := u) n0m
      (by rw [e0]; exact k0)
      (fun x hx lx => by
        rw [e0] at hx
        have xm := g.cmp_mem hu hx
        by_cases e : x = n0
        · exact e
        · exact absurd ⟨x, xm, by rw [e0] at lx; exact lx, hx, e⟩ hone)
    have inTop : ∀ x, x ∈ g.verts → g.Cmp i u x → x = n0 ∨ NL g.C.edge g.r n0 x := by
      intro x xm cx
      have := (top x xm).1 (by rw [e0]; exact cx)
      exact this
    apply ne
    rw [hP.merged n0m n0l hu (inTop u hu (sccJ_refl hul)),
      hP.merged n0m n0l hw (inTop w hw c)]

theorem PostP.rep_of_post1 (hP : g.PostP i s0 s1) {u : Nat} (hu : u ∈ g.verts)
    (r : g.Post1Rep i u) : s1.find u = u := by
  rcases r with hl | ⟨lt, hm, hn⟩
  · exact hP.merged hu hl hu (Or.inl rfl)
  · rcases hP.cases hu with ⟨a, am, al, hv, e⟩ | ⟨gt, _, e⟩ | ⟨lt', _⟩
    · exfalso
      rcases hv with h1 | h1
      · rw [h1] at lt; omega
      · exact hn a am al h1
    · rw [e]
      exact g.isMin_unique (hP.st.A u hu gt) hm
    · omega

theorem PostP.post1_of_key (hP : g.PostP i s0 s1) {y : Nat} (k : g.Key i s1 y) : g.Post1Rep i y := by
  obtain ⟨x, xm, xl, rfl⟩ := k
  rcases hP.cases xm with ⟨a, am, al, hv, e⟩ | ⟨gt, hun, e⟩ | ⟨lt, _⟩
  · rw [e]; exact Or.inl al
  · rw [e]
    have m := hP.st.A x xm gt
    have yl : i + 1 ≤ g.lv (s0.find x) := m.1.2.1
    refine Or.inr ⟨by omega, ⟨sccJ_refl yl, fun s hs => m.2 s (sccJ_trans m.1 hs)⟩, ?_⟩
    intro a am al nl
    have c : g.Cmp (g.lv a + 1) (s0.find x) x := by rw [al]; exact sccJ_symm m.1
    exact (hun a am al).2 (nl_class g.C g.r g.verts nl c)
  · omega

/-- A class header of a non-trivial component: its level, minimality, and a second level vertex. -/
theorem PostP.head_data (hP : g.PostP i s0 s1) {h : Nat} (kh : g.Key i s1 h)
    (hmin : g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 h w) h)
    (hne : ∃ w, w ≠ h ∧ g.Key i s1 w ∧ g.Cp i s1 h w) :
    h ∈ g.verts ∧ g.lv h = i ∧ g.IsMin (g.Cmp i h) h ∧
      ∃ a, a ∈ g.verts ∧ g.lv a = i ∧ a ≠ h ∧ g.Cmp i h a := by
  obtain ⟨xy, xym, xyl, exy⟩ := kh
  obtain ⟨w, wy, ⟨xw, xwm, xwl, exw⟩, cpw⟩ := hne
  have cpw' : g.Cp i s1 (s1.find xy) (s1.find xw) := by rw [← exy, ← exw]; exact cpw
  have cxx : g.Cmp i xy xw := (hP.cp_iff xym xwm xyl xwl).1 cpw'
  have nef : s1.find xy ≠ s1.find xw := fun e' => wy (by rw [exw, ← e', ← exy])
  obtain ⟨n0, n0m, n0l, k0⟩ := hP.has_level xym xwm xyl xwl cxx nef
  have hm : h ∈ g.verts := (hP.key_lv ⟨xy, xym, xyl, exy⟩).1
  have cyy : g.Cmp i xy h := by
    rw [exy]; exact (hP.props xym xyl).2.2.1
  have ymin : g.IsMin (g.Cmp i xy) h := by
    refine ⟨cyy, fun x' hx' => ?_⟩
    have x'm := g.cmp_mem xym hx'
    have x'l : i ≤ g.lv x' := hx'.2.1
    have cp : g.Cp i s1 h (s1.find x') := by
      rw [exy]; exact (hP.cp_iff xym x'm xyl x'l).2 hx'
    have := hmin.2 (s1.find x') ⟨⟨x', x'm, x'l, rfl⟩, cp⟩
    exact Nat.le_trans this (hP.props x'm x'l).2.2.2
  have hl : g.lv h = i := g.min_level n0m k0 n0l hm ymin
  have hle : i ≤ g.lv h := Nat.le_of_eq hl.symm
  have hmin2 : g.IsMin (g.Cmp i h) h :=
    ⟨sccJ_refl hle, fun s hs => ymin.2 s (sccJ_trans cyy hs)⟩
  obtain ⟨x2, x2m, x2l, k2, x2ne⟩ := hP.two_level xym xwm xyl xwl cxx nef n0m n0l k0
  by_cases e : n0 = h
  · exact ⟨hm, hl, hmin2, x2, x2m, x2l, fun e' => x2ne (e'.trans e.symm),
      sccJ_trans (sccJ_symm cyy) k2⟩
  · exact ⟨hm, hl, hmin2, n0, n0m, n0l, e, sccJ_trans (sccJ_symm cyy) k0⟩

theorem PostP.cond_of_speccl (hP : g.PostP i s0 s1) {h u : Nat} (hs : g.SpecCl h u) (hl : g.lv h = i) :
    g.Key i s1 h ∧ g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 h w) h ∧
      (∃ w, w ≠ h ∧ g.Key i s1 w ∧ g.Cp i s1 h w) ∧ u ≠ h ∧ g.Key i s1 u ∧ g.Cp i s1 h u := by
  obtain ⟨hm, hmin, une, cu, pu, _⟩ := hs
  rw [hl] at hmin cu pu
  have um : u ∈ g.verts := g.cmp_mem hm cu
  have hle : i ≤ g.lv h := Nat.le_of_eq hl.symm
  have ule : i ≤ g.lv u := cu.2.1
  have fh : s1.find h = h := hP.merged hm hl hm (Or.inl rfl)
  have fu : s1.find u = u := hP.rep_of_post1 um pu
  have kh : g.Key i s1 h := ⟨h, hm, hle, fh.symm⟩
  have ku : g.Key i s1 u := ⟨u, um, ule, fu.symm⟩
  have cp : g.Cp i s1 h u := by
    have := (hP.cp_iff hm um hle ule).2 cu
    rw [fh, fu] at this; exact this
  refine ⟨kh, ⟨⟨kh, g.cp_refl i s1 h⟩, fun w hw => ?_⟩, ⟨u, une, ku, cp⟩, une, ku, cp⟩
  obtain ⟨x, xm, xl, ex⟩ := hw.1
  have cpw : g.Cp i s1 (s1.find h) (s1.find x) := by rw [fh, ← ex]; exact hw.2
  have chx : g.Cmp i h x := (hP.cp_iff hm xm hle xl).1 cpw
  have chw : g.Cmp i h w := by rw [ex]; exact sccJ_trans chx (hP.props xm xl).2.2.1
  exact hmin.2 w chw

theorem PostP.speccl_of_cond (hP : g.PostP i s0 s1) {h u : Nat} (kh : g.Key i s1 h)
    (hmin : g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 h w) h)
    (hne : ∃ w, w ≠ h ∧ g.Key i s1 w ∧ g.Cp i s1 h w) (une : u ≠ h) (ku : g.Key i s1 u)
    (cp : g.Cp i s1 h u) : g.lv h = i ∧ g.SpecCl h u := by
  obtain ⟨hm, hl, hmin2, a, am, al, ane, ca⟩ := hP.head_data kh hmin hne
  have ku0 := ku
  obtain ⟨xh, xhm, xhl, exh⟩ := kh
  obtain ⟨xu, xum, xul, exu⟩ := ku
  have cpu : g.Cp i s1 (s1.find xh) (s1.find xu) := by rw [← exh, ← exu]; exact cp
  have cxu : g.Cmp i xh xu := (hP.cp_iff xhm xum xhl xul).1 cpu
  have chx : g.Cmp i xh h := by rw [exh]; exact (hP.props xhm xhl).2.2.1
  have cuu : g.Cmp i xu u := by rw [exu]; exact (hP.props xum xul).2.2.1
  have chu : g.Cmp i h u := sccJ_trans (sccJ_symm chx) (sccJ_trans cxu cuu)
  refine ⟨hl, ?_⟩
  unfold SpecCl
  rw [hl]
  exact ⟨hm, hmin2, une, chu, hP.post1_of_key ku0, a, am, al, ane, ca⟩

/-! ### Clusters and types after a level -/

theorem FinP.fl_of_speccl (F : g.FinP i s0 s1 s' fl) {h u : Nat} (hs : g.SpecCl h u)
    (hl : g.lv h = i) : fl := by
  obtain ⟨hm, hmin, une, cu, pu, _⟩ := hs
  rw [hl] at cu pu
  have um : u ∈ g.verts := g.cmp_mem hm cu
  have ule : i ≤ g.lv u := cu.2.1
  have hle : i ≤ g.lv h := Nat.le_of_eq hl.symm
  have fh : s1.find h = h := F.post.merged hm hl hm (Or.inl rfl)
  have fu : s1.find u = u := F.post.rep_of_post1 um pu
  obtain ⟨n, hn⟩ := F.post.split hm um hle ule cu (by rw [fh, fu]; exact fun e => une e.symm)
  exact F.flag n hn

theorem FinP.cl_spec (F : g.FinP i s0 s1 s' fl)
    (hcl : ∀ h u, s0.cl h u ↔ (i + 1 ≤ g.lv h ∧ g.SpecCl h u)) :
    ∀ h u, s'.cl h u ↔ (i ≤ g.lv h ∧ g.SpecCl h u) := by
  intro h u
  have old : s1.cl h u ↔ (i + 1 ≤ g.lv h ∧ g.SpecCl h u) := by rw [F.post.cl]; exact hcl h u
  have noeq : ¬ (g.lv h = i ∧ g.SpecCl h u) → (s1.cl h u ↔ (i ≤ g.lv h ∧ g.SpecCl h u)) := by
    intro nc
    rw [old]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨by omega, b⟩
    · rintro ⟨a, b⟩
      have : g.lv h ≠ i := fun e => nc ⟨e, b⟩
      exact ⟨by omega, b⟩
  by_cases hfl : fl
  · obtain ⟨_, _, _, hc⟩ := F.scc hfl
    rw [hc]
    by_cases cond : g.Key i s1 h ∧ g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 h w) h ∧
        ∃ w, w ≠ h ∧ g.Key i s1 w ∧ g.Cp i s1 h w
    · rw [if_pos cond]
      obtain ⟨kh, hmin, hne⟩ := cond
      obtain ⟨hm, hl, _, _⟩ := F.post.head_data kh hmin hne
      constructor
      · rintro ⟨une, ku, cp⟩
        exact ⟨Nat.le_of_eq hl.symm, (F.post.speccl_of_cond kh hmin hne une ku cp).2⟩
      · rintro ⟨_, sp⟩
        have c := F.post.cond_of_speccl sp hl
        exact ⟨c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2⟩
    · rw [if_neg cond]
      apply noeq
      rintro ⟨hl, sp⟩
      obtain ⟨c1, c2, c3, _⟩ := F.post.cond_of_speccl sp hl
      exact cond ⟨c1, c2, c3⟩
  · rw [F.nofl hfl]
    apply noeq
    rintro ⟨hl, sp⟩
    exact hfl (F.fl_of_speccl sp hl)

theorem FinP.typ_spec (F : g.FinP i s0 s1 s' fl)
    (ht : ∀ v ∈ g.verts, s1.typ v = tsel (g.IrrMem (i + 1) v) (i ≤ g.lv v) (g.BaseT v)) :
    ∀ v ∈ g.verts, s'.typ v = tsel (g.IrrMem i v) (i ≤ g.lv v) (g.BaseT v) := by
  intro v hv
  have tail : ¬ (∃ h u, g.lv h = i ∧ g.SpecCl h u ∧ (v = h ∨ v = u)) →
      s1.typ v = tsel (g.IrrMem i v) (i ≤ g.lv v) (g.BaseT v) := by
    intro new
    have eqv : g.IrrMem i v ↔ g.IrrMem (i + 1) v :=
      ⟨fun m => ((g.irrMem_succ i v).1 m).resolve_right new, fun m => (g.irrMem_succ i v).2 (Or.inl m)⟩
    rw [ht v hv]
    exact tsel_congr eqv.symm Iff.rfl _
  by_cases hfl : fl
  · obtain ⟨_, hf, hty, _⟩ := F.scc hfl
    have K : (∃ w, w ≠ v ∧ g.Key i s1 w ∧ g.Key i s1 v ∧ g.Cp i s1 v w) ↔
        ∃ h u, g.lv h = i ∧ g.SpecCl h u ∧ (v = h ∨ v = u) := by
      constructor
      · rintro ⟨w, wne, kw, kv, cp⟩
        obtain ⟨xv, xvm, xvl, exv⟩ := kv
        have hm := (hf xv).1 ⟨xv, xvm, xvl, rfl⟩
        have cvh : g.Cp i s1 v (s'.find xv) := by rw [exv]; exact hm.1.2
        have kh : g.Key i s1 (s'.find xv) := hm.1.1
        have hmin : g.IsMin (fun w => g.Key i s1 w ∧ g.Cp i s1 (s'.find xv) w) (s'.find xv) :=
          ⟨⟨kh, g.cp_refl i s1 _⟩, fun w hw => hm.2 w ⟨hw.1, g.cp_trans hm.1.2 hw.2⟩⟩
        have kv' : g.Key i s1 v := ⟨xv, xvm, xvl, exv⟩
        by_cases e : v = s'.find xv
        · have wne' : w ≠ s'.find xv := fun e' => wne (e'.trans e.symm)
          have cp' : g.Cp i s1 (s'.find xv) w := by rw [← e]; exact cp
          have hne : ∃ w, w ≠ s'.find xv ∧ g.Key i s1 w ∧ g.Cp i s1 (s'.find xv) w :=
            ⟨w, wne', kw, cp'⟩
          obtain ⟨hl, sp⟩ := F.post.speccl_of_cond kh hmin hne wne' kw cp'
          exact ⟨_, w, hl, sp, Or.inl e⟩
        · have cp' : g.Cp i s1 (s'.find xv) v := g.cp_symm cvh
          have hne : ∃ w, w ≠ s'.find xv ∧ g.Key i s1 w ∧ g.Cp i s1 (s'.find xv) w :=
            ⟨v, e, kv', cp'⟩
          obtain ⟨hl, sp⟩ := F.post.speccl_of_cond kh hmin hne e kv' cp'
          exact ⟨_, v, hl, sp, Or.inr rfl⟩
      · rintro ⟨h, u, hl, sp, hv'⟩
        obtain ⟨kh, hmin, hne, une, ku, cp⟩ := F.post.cond_of_speccl sp hl
        rcases hv' with e | e
        · rw [e]
          exact ⟨u, une, ku, kh, cp⟩
        · rw [e]
          exact ⟨h, fun e' => une e'.symm, kh, ku, g.cp_symm cp⟩
    rw [hty v]
    by_cases new : ∃ h u, g.lv h = i ∧ g.SpecCl h u ∧ (v = h ∨ v = u)
    · rw [if_pos (K.2 new)]
      exact (tsel_m ((g.irrMem_succ i v).2 (Or.inr new)) _ _).symm
    · rw [if_neg (fun c => new (K.1 c))]
      exact tail new
  · rw [F.nofl hfl]
    apply tail
    rintro ⟨h, u, hl, sp, _⟩
    exact hfl (F.fl_of_speccl sp hl)

/-! ### The outputs after each level and after the whole run -/

/-- The parent, cluster and type arrays after all levels `≥ j` (the closed forms restricted to those levels). -/
structure Out (j : Nat) (s : SglSt) : Prop where
  par : ∀ x ∈ g.verts, ∀ n', s.par x = some n' ↔ g.SpecPar n' x ∧ j ≤ g.lv n'
  cl : ∀ h u, s.cl h u ↔ (j ≤ g.lv h ∧ g.SpecCl h u)
  typ : ∀ v ∈ g.verts, s.typ v = tsel (g.IrrMem j v) (j ≤ g.lv v) (g.BaseT v)

theorem level_out (hst : g.Start i s0) (ho : g.Out (i + 1) s0) (ls : g.LevelStep i s0 s') :
    g.Out i s' := by
  obtain ⟨ns, s1, fl, nd, hmem, hP1, hscc, hno⟩ := ls
  have fp0 : g.FindP i (fun _ => False) s0 s0 := fun u _ => Or.inr ⟨fun a da => da.elim, rfl⟩
  have par0 : g.ParD i (fun _ => False) s0 := by
    intro x hx n'
    rw [ho.par x hx n']
    exact and_congr Iff.rfl ⟨Or.inl, fun a => a.elim id (fun f => f.elim)⟩
  have typ0 : g.TypD i (fun _ => False) s0 := by
    intro v hv
    rw [ho.typ v hv]
    exact tsel_congr Iff.rfl ⟨Or.inl, fun a => a.elim id (fun f => f.elim)⟩ _
  obtain ⟨fp, cl, flg⟩ := p1_run hst hP1 (fun _ => False) fp0 rfl (fun a da => da.elim)
    (fun a ha => (hmem a).1 ha) nd (fun a _ h => h)
  obtain ⟨par1, typ1⟩ := p1_run_pt hst hP1 (fun _ => False) fp0 rfl (fun a da => da.elim)
    (fun a ha => (hmem a).1 ha) nd (fun a _ h => h) par0 typ0
  have post : g.PostP i s0 s1 :=
    ⟨hst, FindP.congr (fun a => ⟨fun h => h.elim (fun f => f.elim) (fun ha => (hmem a).1 ha),
      fun h => Or.inr ((hmem a).2 h)⟩) fp, cl⟩
  have F : g.FinP i s0 s1 s' fl :=
    ⟨post, fun n hn => flg n ((hmem n).2 ⟨hn.1, hn.2.1⟩) hn, hscc, hno⟩
  have parEq : s'.par = s1.par := by
    by_cases hfl : fl
    · exact (F.scc hfl).1
    · rw [F.nofl hfl]
  have typ1' : ∀ v ∈ g.verts, s1.typ v = tsel (g.IrrMem (i + 1) v) (i ≤ g.lv v) (g.BaseT v) := by
    intro v hv
    rw [typ1 v hv]
    refine tsel_congr Iff.rfl ⟨?_, ?_⟩ _
    · rintro (c | c | c)
      · omega
      · exact c.elim
      · have := ((hmem v).1 c).2
        omega
    · intro c
      by_cases e : g.lv v = i
      · exact Or.inr (Or.inr ((hmem v).2 ⟨hv, e⟩))
      · exact Or.inl (by omega)
  refine ⟨?_, F.cl_spec ho.cl, F.typ_spec typ1'⟩
  intro x hx n'
  rw [parEq, par1 x hx n']
  constructor
  · rintro ⟨sp, c⟩
    refine ⟨sp, ?_⟩
    rcases c with c | c | c
    · omega
    · exact c.elim
    · have := ((hmem n').1 c).2
      omega
  · rintro ⟨sp, c⟩
    refine ⟨sp, ?_⟩
    by_cases e : g.lv n' = i
    · exact Or.inr (Or.inr ((hmem n').2 ⟨specPar_mem hx sp, e⟩))
    · exact Or.inl (by omega)

theorem run_out : ∀ k (s s' : SglSt), g.Inv k s → g.Out k s → g.RunDown k s s' →
    g.Inv 0 s' ∧ g.Out 0 s' := by
  intro k
  induction k with
  | zero => intro s s' hI ho e; rw [RunDown] at e; rw [e]; exact ⟨hI, ho⟩
  | succ k ih =>
    intro s s'' hI ho rd
    obtain ⟨s1, ls, rd'⟩ := rd
    exact ih s1 s'' (level_inv hI ls) (level_out hI ho ls) rd'

theorem out_init (L : Nat) (hL : ∀ u ∈ g.verts, g.lv u < L) : g.Out L sInit := by
  refine ⟨fun x hx n' => ?_, fun h u => ?_, fun v hv => ?_⟩
  · constructor
    · intro e
      simp [sInit] at e
    · rintro ⟨sp, le⟩
      have := hL n' (specPar_mem hx sp)
      omega
  · constructor
    · intro e
      exact (show False from e).elim
    · rintro ⟨le, sp⟩
      have := hL h sp.1
      omega
  · have h1 : ¬ g.IrrMem L v := by
      rintro ⟨h, u, le, sp, _⟩
      have := hL h sp.1
      omega
    have h2 : ¬ L ≤ g.lv v := by
      have := hL v hv
      omega
    exact (tsel_0 h1 h2 _).symm

/-- **Round M02.**  The direct run of `sreedhar_gao_lee_loops` computes the closed-form specification: the
union-find representative is the preorder minimum of the strongly connected component, the parent of `x` is
`n` iff `x` is a representative of the natural loop of `n` just below `n`, the cluster list of a header is
`SpecCl`, and the type is `IRREDUCIBLE` (3) for cluster headers and members, else `REDUCIBLE` (2) for a back-J
target, else `SELF` (1) for a self loop, else `NONHEADER` (0). -/
theorem sgl_spec_correct (L : Nat) (hL : ∀ u ∈ g.verts, g.lv u < L) {s : SglSt}
    (rd : g.RunDown L sInit s) :
    (∀ u ∈ g.verts, g.IsMin (g.Cmp 0 u) (s.find u)) ∧
    (∀ x ∈ g.verts, ∀ n', s.par x = some n' ↔ g.SpecPar n' x) ∧
    (∀ h u, s.cl h u ↔ g.SpecCl h u) ∧
    (∀ v ∈ g.verts, s.typ v = if g.IrrMem 0 v then 3 else g.BaseT v) := by
  obtain ⟨hI, ho⟩ := run_out L sInit s (inv_init L hL) (out_init L hL) rd
  refine ⟨fun u hu => hI.A u hu (Nat.zero_le _), fun x hx n' => ?_, fun h u => ?_, fun v hv => ?_⟩
  · rw [ho.par x hx n']
    exact ⟨fun a => a.1, fun a => ⟨a, Nat.zero_le _⟩⟩
  · rw [ho.cl h u]
    exact ⟨fun a => a.2, fun a => ⟨Nat.zero_le _, a⟩⟩
  · rw [ho.typ v hv]
    by_cases m : g.IrrMem 0 v
    · rw [tsel_m m, if_pos m]
    · rw [tsel_c m (Nat.zero_le _), if_neg m]


end SglCtx

end LNF.Irreducible
