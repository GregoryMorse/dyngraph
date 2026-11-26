module

public import LNF.Irreducible.SglConvF

public section

/-! The Steensgaard-to-SGL converter (round M04, part 4): **P2a**, the reach-under body of the converter.

The converter runs `reachUnder(x, seeds)` where `findLoopParent(z, x)` climbs the Steensgaard parents of `z`
while the parent is deeper than `x` (`lpar`), and the expansion of a popped `y` reads the predecessors of `y`
together with the predecessors of the entries of the multi-entry region headed by `y`
(`steensgaard[2][y]`, `StEnt`).  `RConv` is that instance of `RUIn` (the specified reach-under loop of
`SglReachUnder.lean`).

`conv_body_iff`: the body of the converter's reach-under for a level-`i` vertex `n` is exactly the set of
vertices whose specification parent is `n`.  The proof compares with the direct SGL instance on an idealised
state `sI` whose union-find map is `lpar` and whose cluster lists are the entry lists (restricted to levels
above `i`); `sI` satisfies the invariant `Inv (i+1)` by `climb_rep` and the region facts (`PredCov`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable (g : SglCtx)

/-- `findLoopParent(z, x)` at level `i = lev x`: the end of the Steensgaard climb from `z` (`z` itself if
the climb is not defined, which does not happen on the vertices read). -/
@[expose] noncomputable def lpar (par : Nat → Option Nat) (i z : Nat) : Nat :=
  if h : ∃ r, g.Climb par i z r then Classical.choose h else z

/-- The converter's `reachUnder` instance for the header at level `i`. -/
@[expose] noncomputable def RConv (par : Nat → Option Nat) (i : Nat) : RUIn where
  pred := fun y z => g.C.edge z y
  ext := fun y z => ∃ u, g.StEnt y u ∧ g.C.edge z u
  rep := g.lpar par i
  anc := g.C.jungle.Anc

/-- The idealised direct-SGL state matching the converter at level `i`. -/
@[expose] noncomputable def sI (par : Nat → Option Nat) (i : Nat) : SglSt where
  find := g.lpar par i
  cl := fun y w => g.StEnt y w ∧ i + 1 ≤ g.lv y
  par := fun _ => none
  typ := fun _ => 0

variable {g}

theorem climb_unique {par : Nat → Option Nat} {i z r r' : Nat} (h : g.Climb par i z r)
    (h' : g.Climb par i z r') : r = r' := by
  induction h generalizing r' with
  | stop nz =>
    cases h' with
    | stop _ => rfl
    | step e lt _ => exact absurd ⟨_, e, lt⟩ nz
  | step e lt _ ih =>
    cases h' with
    | stop nz => exact absurd ⟨_, e, lt⟩ nz
    | @step _ p' _ e' lt' c' =>
      have := Option.some.inj (e.symm.trans e')
      subst this
      exact ih c'

theorem lpar_spec (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) {z : Nat}
    (hz : z ∈ g.verts) (i : Nat) :
    (g.lv z ≤ i → g.lpar par i z = z) ∧
    (i < g.lv z → g.IsMin (g.Cmp (i + 1) z) (g.lpar par i z)) := by
  obtain ⟨c1, c2⟩ := g.climb_rep par hP hz i
  constructor
  · intro le
    have cl := c1 le
    have ex : ∃ r, g.Climb par i z r := ⟨z, cl⟩
    unfold lpar
    rw [dif_pos ex]
    exact climb_unique (Classical.choose_spec ex) cl
  · intro lt
    obtain ⟨r, hr, cl⟩ := c2 lt
    have ex : ∃ r, g.Climb par i z r := ⟨r, cl⟩
    unfold lpar
    rw [dif_pos ex]
    rw [climb_unique (Classical.choose_spec ex) cl]
    exact hr

theorem lpar_mem (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) {z : Nat}
    (hz : z ∈ g.verts) (i : Nat) : g.lpar par i z ∈ g.verts := by
  by_cases le : g.lv z ≤ i
  · rw [(lpar_spec par hP hz i).1 le]; exact hz
  · exact g.cmp_mem hz ((lpar_spec par hP hz i).2 (by omega)).1

theorem stEnt_mem {y u : Nat} (h : g.StEnt y u) : u ∈ g.verts := by
  obtain ⟨S0, A, S, ph, hT, D, hq, hu, _⟩ := h
  exact (steen_inv hT D.steen).vs u hu.1

theorem stEnt_cmp {y u : Nat} (h : g.StEnt y u) : g.Cmp (g.lv y) y u := by
  obtain ⟨S0, A, S, ph, hT, D, hq, hu, _⟩ := h
  exact sccJ_symm ((steen_inv hT D.steen).cmp_hdr hq hu.1 (Nat.le_refl _))

/-- The idealised state satisfies the invariant at the start of level `i`. -/
theorem sI_inv (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) (i : Nat) :
    g.Inv (i + 1) (g.sI par i) where
  A := fun u hu le => (lpar_spec par hP hu i).2 (by omega)
  B := fun u hu lt => (lpar_spec par hP hu i).1 (by omega)
  C := by
    intro u z hu le ez nc
    show g.C.edge z (g.lpar par i u) ∨ ∃ w, (g.StEnt (g.lpar par i u) w ∧ i + 1 ≤ g.lv (g.lpar par i u)) ∧
      g.C.edge z w
    have hr := (lpar_spec par hP hu i).2 (by omega)
    by_cases ru : g.lpar par i u = u
    · left; rw [ru]; exact ez
    · right
      obtain ⟨m, hm, eqv, a, ca, la⟩ := g.cmp_minlevel (g.lv u - (i + 1)) rfl le
      have cuu : g.Cmp m u u := sccJ_refl ca.1
      have cur : g.Cmp m u (g.lpar par i u) := (eqv _).1 hr.1
      obtain ⟨A, S, ⟨S0, hT, hSR⟩, hS⟩ := levelscc_is_region hu
        ⟨u, g.lpar par i u, cuu, cur, fun e => ru e.symm⟩ ⟨a, la, ca⟩
      obtain ⟨ph, D⟩ := steen_regH hT hSR
      have hI := steen_inv hT hSR
      have Su : S u := (hS u).2 cuu
      have nSz : ¬ S z := fun s => nc ((eqv z).2 ((hS z).1 s))
      have uE : Entries (cutE g.C.edge A) g.r S u := ⟨Su, Or.inr ⟨z, nSz, ez, hI.disj u Su⟩⟩
      have hmin : g.IsMin S (g.lpar par i u) :=
        ⟨(hS _).2 cur, fun s hs => hr.2 s ((eqv s).2 ((hS s).1 hs))⟩
      by_cases multi : ∃ e, Entries (cutE g.C.edge A) g.r S e ∧ e ≠ g.lpar par i u
      · exact ⟨u, ⟨⟨S0, A, S, ph, hT, D, hmin, uE, multi⟩, hr.1.2.1⟩, ez⟩
      · exact absurd ⟨u, uE, fun e => ru e.symm⟩ multi
  D := fun y w h => ⟨h.2, g.stEnt_cmp h.1⟩

theorem sI_ctx (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) {n : Nat}
    (hn : n ∈ g.verts) :
    g.P1Ctx (g.lv n) (g.sI par (g.lv n)) (g.sI par (g.lv n)) (fun _ => False) n :=
  ⟨sI_inv par hP _, fun _ _ => Or.inr ⟨fun _ h => h.elim, rfl⟩, rfl, fun _ h => h.elim, hn, rfl,
    fun h => h⟩

theorem step_conv_iff (par : Nat → Option Nat) (i n y z : Nat) (hy : i + 1 ≤ g.lv y) :
    (g.RConv par i).step n y z ↔ (g.RUs (g.sI par i)).step n y z := by
  constructor
  · rintro ⟨w, hw, e, a, ne⟩
    refine ⟨w, ?_, e, a, ne⟩
    rcases hw with p | ⟨u, hu, ew⟩
    · exact Or.inl p
    · exact Or.inr ⟨u, ⟨hu, hy⟩, ew⟩
  · rintro ⟨w, hw, e, a, ne⟩
    refine ⟨w, ?_, e, a, ne⟩
    rcases hw with p | ⟨u, hu, ew⟩
    · exact Or.inl p
    · exact Or.inr ⟨u, hu.1, ew⟩

theorem step_conv_mem (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) (i n : Nat)
    {y z : Nat} (hy : y ∈ g.verts) (st : (g.RConv par i).step n y z) : z ∈ g.verts := by
  obtain ⟨w, hw, e, _, _⟩ := st
  have wm : w ∈ g.verts := by
    rcases hw with p | ⟨u, hu, ew⟩
    · exact g.predc w y p hy
    · exact g.predc w u ew (stEnt_mem hu)
  have : z = g.lpar par i w := e
  rw [this]
  exact lpar_mem par hP wm i

theorem seeds_mem (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) (i : Nat) {n y : Nat}
    (hn : n ∈ g.verts) (h : g.seeds (g.sI par i) n y) : y ∈ g.verts := by
  obtain ⟨⟨z, ez, e⟩, _, _⟩ := h
  have : y = g.lpar par i z := e
  rw [this]
  exact lpar_mem par hP (g.predc z n ez hn) i

/-- **P2a.** The body of the converter's `reachUnder` for a vertex `n` of dominator level `i` is exactly the
set of vertices whose specification parent is `n`. -/
theorem conv_body_iff (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) {n : Nat}
    (hn : n ∈ g.verts) (x : Nat) :
    RUIn.Body (g.RConv par (g.lv n)) n (g.seeds (g.sI par (g.lv n)) n) x ↔ g.SpecPar n x := by
  have ctx := sI_ctx par hP hn
  have fwd : ∀ y, RUIn.Body (g.RConv par (g.lv n)) n (g.seeds (g.sI par (g.lv n)) n) y →
      y ∈ g.verts ∧ RUIn.Body (g.RUs (g.sI par (g.lv n))) n (g.seeds (g.sI par (g.lv n)) n) y := by
    intro y b
    induction b with
    | init s => exact ⟨seeds_mem par hP _ hn s, RUIn.Body.init s⟩
    | @step y z _ st ih =>
      obtain ⟨ym, bru⟩ := ih
      have sp := (body_specPar ctx ym).1 bru
      have hy : g.lv n + 1 ≤ g.lv y := nl_lv hn sp.1
      exact ⟨step_conv_mem par hP _ _ ym st, RUIn.Body.step bru ((step_conv_iff par _ _ _ _ hy).1 st)⟩
  have bwd : ∀ y, RUIn.Body (g.RUs (g.sI par (g.lv n))) n (g.seeds (g.sI par (g.lv n)) n) y →
      y ∈ g.verts ∧ RUIn.Body (g.RConv par (g.lv n)) n (g.seeds (g.sI par (g.lv n)) n) y := by
    intro y b
    induction b with
    | init s => exact ⟨seeds_mem par hP _ hn s, RUIn.Body.init s⟩
    | @step y z bru st ih =>
      obtain ⟨ym, bco⟩ := ih
      have sp := (body_specPar ctx ym).1 bru
      have hy : g.lv n + 1 ≤ g.lv y := nl_lv hn sp.1
      have st' := (step_conv_iff par _ _ _ _ hy).2 st
      exact ⟨step_conv_mem par hP _ _ ym st', RUIn.Body.step bco st'⟩
  constructor
  · intro b
    obtain ⟨xm, bru⟩ := fwd x b
    exact (body_specPar ctx xm).1 bru
  · intro sp
    have xm : x ∈ g.verts := nl_mem hn sp.1
    exact (bwd x ((body_specPar ctx xm).2 sp)).2

/-- The converter's seeds are non-empty exactly when some vertex has specification parent `n`. -/
theorem conv_seeds_iff (par : Nat → Option Nat) (hP : ∀ z p, g.SteenPar z p → par z = p) {n : Nat}
    (hn : n ∈ g.verts) :
    (∃ m, g.seeds (g.sI par (g.lv n)) n m) ↔ ∃ x, g.SpecPar n x := by
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m, (conv_body_iff par hP hn m).1 (RUIn.Body.init hm)⟩
  · rintro ⟨x, sp⟩
    have b := (conv_body_iff par hP hn x).2 sp
    clear sp
    induction b with
    | init s => exact ⟨_, s⟩
    | step _ _ ih => exact ih

end SglCtx

end LNF.Irreducible
