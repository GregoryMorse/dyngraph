module

public import LNF.Irreducible.SglConvJ

public section

/-! The Steensgaard-to-SGL converter (round M04, part 8): **the converter equals the specification**.

* `conv_run_inv`: along a sweep over the dominator-level order the invariant `ConvInv` holds;
* `conv_final`: after the whole sweep the invariant yields the closed forms (P2b-P2e);
* `sgl_conversion_correct`: **converter ∘ Steensgaard = SglSpec** (parent, cluster lists, types);
* `sgl_conversion_eq_direct`: with `sgl_spec_correct`, **converter ∘ Steensgaard = direct SGL**;
* `conv_run_exists`: the sweep is total (every iteration has a terminating `reachUnder`). -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

namespace SglCtx
variable {g : SglCtx} {par0 : Nat → Option Nat} {styp : Nat → Nat}

theorem conv_run_inv (h0 : 0 ∉ g.verts) (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) {ord : List Nat} (hnd : ord.Nodup)
    (hsort : ord.Pairwise (fun a b => g.lv b ≤ g.lv a)) (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) :
    ∀ {rest : List Nat} {c c' : CS}, g.ConvRun par0 styp rest c c' → ∀ p, ord = p ++ rest →
      g.ConvInv par0 styp p c → g.ConvInv par0 styp ord c' := by
  intro rest c c' r
  induction r with
  | nil c =>
    intro p e I
    rw [e, List.append_nil]
    exact I
  | @cons x xs c c1 c2 st _ ih =>
    intro p e I
    have e' : ord = (p ++ [x]) ++ xs := by rw [e]; simp
    have xo : x ∈ ord := by rw [e]; simp
    have hx : x ∈ g.verts := (hcov x).1 xo
    have nd : (p ++ x :: xs).Pairwise (fun a b => a ≠ b) := by
      have := hnd
      rw [e] at this
      exact this
    have so : (p ++ x :: xs).Pairwise (fun a b => g.lv b ≤ g.lv a) := by
      have := hsort
      rw [e] at this
      exact this
    obtain ⟨_, ndr, ndc⟩ := List.pairwise_append.1 nd
    obtain ⟨_, sor, soc⟩ := List.pairwise_append.1 so
    have xp : x ∉ p := fun h => ndc x h x (List.mem_cons_self) rfl
    have lowp : ∀ y ∈ p, g.lv x ≤ g.lv y := fun y hy => soc y hy x (List.mem_cons_self)
    have closed : ∀ y ∈ g.verts, g.lv x < g.lv y → y ∈ p := by
      intro y hy lt
      have yo : y ∈ ord := (hcov y).2 hy
      rw [e] at yo
      rcases List.mem_append.1 yo with h | h
      · exact h
      · exfalso
        rcases List.mem_cons.1 h with e2 | h2
        · rw [e2] at lt; omega
        · have := (List.pairwise_cons.1 sor).1 y h2
          omega
    exact ih (p ++ [x]) e' (conv_step_inv h0 hP hT hx xp lowp closed I st)

/-- **After the sweep the state is the specification.** -/
theorem conv_final (h0 : 0 ∉ g.verts) (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) {ord : List Nat} (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts)
    {c : CS} (I : g.ConvInv par0 styp ord c) :
    (∀ x ∈ g.verts, ∀ n', c.par x = some n' ↔ g.SpecPar n' x) ∧
    (∀ h u, c.cl h u ↔ g.SpecCl h u) ∧
    (∀ v ∈ g.verts, c.typ v = if g.IrrMem 0 v then 3 else g.BaseT v) := by
  -- a touched specification parent has been processed
  have ad_of : ∀ {z x : Nat}, z ∈ g.verts → g.Touched par0 x → g.SpecPar x z → g.Ad par0 ord z :=
    fun hz t sp => ⟨_, (hcov _).2 (specPar_mem hz sp), t, sp⟩
  refine ⟨?_, ?_, ?_⟩
  · intro z hz n'
    rcases I.par z hz with ⟨y, _, tch, sp, e⟩ | ⟨nad, hh⟩
    · rw [e]
      constructor
      · intro h
        have := Option.some.inj h
        rw [← this]; exact sp
      · intro sp'
        rw [specPar_unique hz sp sp']
    · rcases hh with ⟨⟨_, fl⟩, e⟩ | ⟨nf, e⟩
      · rw [e]
        constructor
        · intro h; cases h
        · intro sp
          obtain ⟨r, hr⟩ := fl
          exact absurd (ad_of hz (flAnc_spec_touched h0 par0 hP hr sp) sp) nad
      · have nfl : ¬ g.Fl par0 z := fun f => nf ⟨(hcov z).2 hz, f⟩
        rw [e]
        by_cases ex : ∃ y, g.SpecPar y z
        · obtain ⟨y, sp⟩ := ex
          have nt : ¬ g.Touched par0 y := fun t => nad (ad_of hz t sp)
          have := (spec_untouched h0 par0 hP hz sp nt).1
          rw [this]
          constructor
          · intro h
            have := Option.some.inj h
            rw [← this]; exact sp
          · intro sp'
            rw [specPar_unique hz sp sp']
        · have nn : ∀ y, ¬ g.SpecPar y z := fun y sp => ex ⟨y, sp⟩
          obtain ⟨p0, hp0⟩ := steenPar_exists (g := g) z
          have e0 : par0 z = p0 := hP z p0 hp0
          rw [e0]
          cases p0 with
          | none =>
            constructor
            · intro h; cases h
            · intro sp; exact (nn n' sp).elim
          | some c' =>
            exfalso
            rcases steenPar_cases hp0 with top | sp
            · have cm : c' ∈ g.verts := par_mem par0 hP e0
              obtain ⟨m, hm⟩ := exists_cmp_min cm (Nat.le_refl (g.lv c'))
              exact nfl ⟨m, (flAnc_iff h0 par0 hP).2 ⟨c', e0, top, hm⟩⟩
            · exact nn c' sp
  · intro h u
    rw [I.cl h u, ← cl_iff h0 par0 hP h u]
    constructor
    · rintro ⟨uo, fl, nad⟩
      refine ⟨fl, fun ⟨x, t, sp⟩ => nad ?_⟩
      exact ad_of ((hcov u).1 uo) t sp
    · rintro ⟨fl, nt⟩
      have um : u ∈ g.verts := by
        obtain ⟨c0, hc0, _⟩ := flAnc_par fl
        obtain ⟨p0, hp0⟩ := steenPar_exists (g := g) u
        have e0 : par0 u = p0 := hP u p0 hp0
        rw [e0] at hc0
        subst hc0
        obtain ⟨S0, A, S, ph, q, hT', D, hq, ho, _⟩ := hp0.some_data
        exact (steen_inv hT' D.steen).vs u ho.1
      exact ⟨(hcov u).2 um, fl, fun ⟨x, _, t, sp⟩ => nt ⟨x, t, sp⟩⟩
  · intro z hz
    rcases I.typ z hz with ⟨_, e⟩ | ⟨nad, hh⟩
    · rw [e]; rfl
    · rcases hh with ⟨⟨_, fl⟩, e⟩ | ⟨nf, e⟩
      · rw [e]
        obtain ⟨r, hr⟩ := fl
        have nsp : ∀ x, ¬ g.SpecPar x z := fun x sp =>
          nad (ad_of hz (flAnc_spec_touched h0 par0 hP hr sp) sp)
        have scl := flAnc_specCl h0 par0 hP hr nsp
        rw [if_pos ⟨r, z, Nat.zero_le _, scl, Or.inr rfl⟩]
      · have nfl : ¬ g.Fl par0 z := fun f => nf ⟨(hcov z).2 hz, f⟩
        rw [e]
        by_cases im : g.IrrMem 0 z
        · rw [if_pos im]
          obtain ⟨h, u, _, scl, hz'⟩ := im
          rcases hz' with e1 | e1
          · rw [e1]
            exact (styp_irr_iff styp hT h).2 (flAnc_irrH par0 (specCl_flAnc h0 par0 hP scl))
          · exact absurd ⟨h, by rw [e1]; exact specCl_flAnc h0 par0 hP scl⟩ nfl
        · rw [if_neg im]
          obtain ⟨t0, ht0⟩ := stTyp_total (g := g) z
          rw [hT z t0 ht0]
          exact stTyp_base hz ht0 im

/-- **Converter ∘ Steensgaard = specification.**  For a sweep over the dominator-level order (decreasing
levels, each vertex once) of `steensgaard_to_sgl` on the Steensgaard arrays `(par0, styp)` of the rooted graph
(a vertex `0` stands for no parent and is not a graph vertex), the converter's parent array is `SpecPar`, its
cluster lists are `SpecCl`, and its types are `IRREDUCIBLE` on cluster headers and members, else `REDUCIBLE`
on back-J targets, else `SELF` on self loops, else `NONHEADER`. -/
theorem sgl_conversion_correct (h0 : 0 ∉ g.verts) (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) {ord : List Nat} (hnd : ord.Nodup)
    (hsort : ord.Pairwise (fun a b => g.lv b ≤ g.lv a)) (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) {c : CS}
    (run : g.ConvRun par0 styp ord (cInit par0 styp) c) :
    (∀ x ∈ g.verts, ∀ n', c.par x = some n' ↔ g.SpecPar n' x) ∧
    (∀ h u, c.cl h u ↔ g.SpecCl h u) ∧
    (∀ v ∈ g.verts, c.typ v = if g.IrrMem 0 v then 3 else g.BaseT v) :=
  conv_final h0 hP hT hcov (conv_run_inv h0 hP hT hnd hsort hcov run [] (by simp) convInv_init)

/-- **Converter ∘ Steensgaard = direct SGL** (`sgl_spec_correct`). -/
theorem sgl_conversion_eq_direct (h0 : 0 ∉ g.verts) (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) {ord : List Nat} (hnd : ord.Nodup)
    (hsort : ord.Pairwise (fun a b => g.lv b ≤ g.lv a)) (hcov : ∀ v, v ∈ ord ↔ v ∈ g.verts) {c : CS}
    (run : g.ConvRun par0 styp ord (cInit par0 styp) c) (L : Nat) (hL : ∀ u ∈ g.verts, g.lv u < L)
    {s : SglSt} (rd : g.RunDown L sInit s) :
    (∀ x ∈ g.verts, ∀ n', c.par x = some n' ↔ s.par x = some n') ∧
    (∀ h u, c.cl h u ↔ s.cl h u) ∧ (∀ v ∈ g.verts, c.typ v = s.typ v) := by
  obtain ⟨p1, p2, p3⟩ := sgl_conversion_correct h0 hP hT hnd hsort hcov run
  obtain ⟨_, d2, d3, d4⟩ := sgl_spec_correct L hL rd
  exact ⟨fun x hx n' => (p1 x hx n').trans (d2 x hx n').symm, fun h u => (p2 h u).trans (d3 h u).symm,
    fun v hv => (p3 v hv).trans (d4 v hv).symm⟩

/-! ### Totality of the sweep -/

theorem conv_stepA_exists (hP : ∀ z p, g.SteenPar z p → par0 z = p) {x : Nat} (hx : x ∈ g.verts)
    (c : CS) : ∃ c1, g.StepA par0 styp x c c1 := by
  by_cases G : g.TouchedP par0 styp x ∧ ∃ m, g.cSeeds par0 x m
  · have fin : ∀ v, RUIn.Body (g.RConv par0 (g.lv x)) x (g.cSeeds par0 x) v → v ∈ g.verts :=
      fun v b => nl_mem hx ((conv_body_iff par0 hP hx v).1 b).1
    obtain ⟨B, run, _⟩ := ru_program (g.RConv par0 (g.lv x)) x (g.cSeeds par0 x) g.verts fin
    refine ⟨⟨fun z => if B z then some x else c.par z, fun z => if B z then g.rule c z else c.typ z,
      fun P w => c.cl P w ∧ ¬ (B w ∧ ConvWalk par0 c w w P), c.key⟩, ?_, fun nG => absurd G nG⟩
    exact fun _ => ⟨B, run, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, rfl⟩
  · exact ⟨c, fun g' => absurd g' G, fun _ => rfl⟩

theorem conv_stepB_exists (hT : ∀ v t, g.StTyp v t → styp v = t) {x : Nat} (c1 : CS) :
    ∃ c', g.StepB par0 styp x c1 c' := by
  by_cases F : ∃ r, g.ChkX par0 styp x r
  · obtain ⟨r, chk⟩ := F
    refine ⟨⟨fun z => if z = x then none else c1.par z, fun z => if z = x then 3 else c1.typ z,
      fun P w => c1.cl P w ∨ (P = r ∧ w = x), fun P => c1.key P ∨ P = r⟩, ?_, fun nF => absurd ⟨r, chk⟩ nF⟩
    exact fun _ => ⟨r, chk, fun _ => rfl, fun _ => rfl, fun _ _ => Iff.rfl, fun _ => Iff.rfl⟩
  · exact ⟨c1, fun F' => absurd F' F, fun _ => rfl⟩

theorem conv_run_exists (hP : ∀ z p, g.SteenPar z p → par0 z = p)
    (hT : ∀ v t, g.StTyp v t → styp v = t) :
    ∀ (l : List Nat), (∀ x ∈ l, x ∈ g.verts) → ∀ c : CS, ∃ c', g.ConvRun par0 styp l c c' := by
  intro l
  induction l with
  | nil => intro _ c; exact ⟨c, ConvRun.nil c⟩
  | cons x xs ih =>
    intro hl c
    obtain ⟨c1, hA⟩ := conv_stepA_exists (styp := styp) hP (hl x (List.mem_cons_self)) c
    obtain ⟨c2, hB⟩ := conv_stepB_exists (par0 := par0) (styp := styp) (g := g) hT (x := x) c1
    obtain ⟨c3, r⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) c2
    exact ⟨c3, ConvRun.cons ⟨c1, hA, hB⟩ r⟩

end SglCtx

end LNF.Irreducible
