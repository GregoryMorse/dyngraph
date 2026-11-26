module

public import LNF.Irreducible.SglConvK

public section

/-! The Steensgaard-to-SGL converter (round M04, part 9): **the Steensgaard arrays exist and are unique**.

The correctness theorem `sgl_conversion_correct` takes the Steensgaard arrays `(par0, styp)` as hypotheses
(`SteenPar`, `StTyp`).  Here the regions of the recursion are shown to be *laminar*: the regions containing a
vertex form a chain (`down_chain`), so the owner of a vertex is unique (`owned_unique`), the parent header of
a region is determined (`regH_ph_unique`), and hence `SteenPar` and `StTyp` are functional
(`steenPar_unique`, `stTyp_unique`).  Therefore the hypotheses of the converter theorem are satisfiable by the
arrays of every rooted graph (`steen_arrays_exist`), and are not vacuous. -/

set_option autoImplicit false
open Classical

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- `Down g A S A' S'`: the region `(A', S')` is reached from `(A, S)` by child steps. -/
inductive SglCtx.Down (g : SglCtx) : (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → (Nat → Prop) → Prop
  | refl {A S : Nat → Prop} : SglCtx.Down g A S A S
  | step {A S S1 A2 S2 : Nat → Prop} : g.ChildOf A S S1 →
      SglCtx.Down g (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x) S1 A2 S2 → SglCtx.Down g A S A2 S2

namespace SglCtx
variable {g : SglCtx}

theorem Down.snoc {A S A1 S1 S' : Nat → Prop} (d : g.Down A S A1 S1) (c : g.ChildOf A1 S1 S') :
    g.Down A S (fun x => A1 x ∨ Entries (cutE g.C.edge A1) g.r S1 x) S' := by
  induction d with
  | refl => exact Down.step c Down.refl
  | step c' _ ih => exact Down.step c' (ih c)

theorem regH_down {S0 A S : Nat → Prop} {ph : Option Nat} (D : g.RegH S0 A S ph) :
    g.Down (fun _ => False) S0 A S := by
  induction D with
  | top => exact Down.refl
  | @child A S ph q S' _ _ hch ih => exact ih.snoc hch

theorem childInv {A S S1 : Nat → Prop} (hI : g.RegInv A S) (c : g.ChildOf A S S1) :
    g.RegInv (fun x => A x ∨ Entries (cutE g.C.edge A) g.r S x) S1 ∧ ∀ v, S1 v → S v := by
  obtain ⟨c0, hc0, hS1, nt⟩ := c
  exact ⟨hI.child hc0 (fun _ => Iff.rfl) hS1 nt, hI.child_sub hc0 (fun _ => Iff.rfl) hS1⟩

theorem Down.inv {A S A' S' : Nat → Prop} (d : g.Down A S A' S') (hI : g.RegInv A S) :
    g.RegInv A' S' ∧ ∀ v, S' v → S v := by
  induction d with
  | refl => exact ⟨hI, fun _ h => h⟩
  | step c _ ih =>
    obtain ⟨hI1, sub1⟩ := childInv hI c
    obtain ⟨r, s⟩ := ih hI1
    exact ⟨r, fun v h => sub1 v (s v h)⟩

theorem child_eq {A S S1 S2 : Nat → Prop} {z : Nat} (h1 : g.ChildOf A S S1) (h2 : g.ChildOf A S S2)
    (z1 : S1 z) (z2 : S2 z) : ∀ v, S1 v ↔ S2 v := by
  obtain ⟨c1, _, e1, _⟩ := h1
  obtain ⟨c2, _, e2, _⟩ := h2
  have a1 := (e1 z).1 z1
  have a2 := (e2 z).1 z2
  intro v
  rw [e1 v, e2 v]
  constructor
  · intro h
    exact ⟨reach_trans a2.1 (reach_trans a1.2 h.1), reach_trans h.2 (reach_trans a1.1 a2.2)⟩
  · intro h
    exact ⟨reach_trans a1.1 (reach_trans a2.2 h.1), reach_trans h.2 (reach_trans a2.1 a1.2)⟩

/-- **Laminarity:** two regions reached from the same region and containing `z` are nested. -/
theorem down_chain {z : Nat} {A S A1 S1 : Nat → Prop} (d1 : g.Down A S A1 S1) :
    ∀ {A2 S2 : Nat → Prop}, g.Down A S A2 S2 → S1 z → S2 z → g.RegInv A S →
      g.Down A1 S1 A2 S2 ∨ g.Down A2 S2 A1 S1 := by
  induction d1 with
  | refl => intro A2 S2 d2 _ _ _; exact Or.inl d2
  | @step A S Sc Af Sf c d ih =>
    intro A2 S2 d2 z1 z2 hI
    cases d2 with
    | refl => exact Or.inr (Down.step c d)
    | @step _ _ Sc2 _ _ c2 d2' =>
      obtain ⟨hIc, subc⟩ := childInv hI c
      obtain ⟨hIc2, subc2⟩ := childInv hI c2
      have zc : Sc z := (d.inv hIc).2 z z1
      have zc2 : Sc2 z := (d2'.inv hIc2).2 z z2
      have e : Sc2 = Sc := funext fun v => propext (child_eq c c2 zc zc2 v).symm
      subst e
      exact ih d2' z1 z2 hIc

theorem top_eq {S0 S0' : Nat → Prop} {z : Nat} (h : g.TopReg S0) (h' : g.TopReg S0') (z1 : S0 z)
    (z2 : S0' z) : S0 = S0' := by
  obtain ⟨c1, _, _, e1, _⟩ := h
  obtain ⟨c2, _, _, e2, _⟩ := h'
  have a1 := (e1 z).1 z1
  have a2 := (e2 z).1 z2
  funext v
  apply propext
  rw [e1 v, e2 v]
  constructor
  · intro h
    exact ⟨reach_trans a2.1 (reach_trans a1.2 h.1), reach_trans h.2 (reach_trans a1.1 a2.2)⟩
  · intro h
    exact ⟨reach_trans a1.1 (reach_trans a2.2 h.1), reach_trans h.2 (reach_trans a2.1 a1.2)⟩

/-- **The owner of a vertex is unique.** -/
theorem owned_unique {S0 S0' A1 S1 A2 S2 : Nat → Prop} {ph1 ph2 : Option Nat} {z : Nat}
    (h : g.TopReg S0) (h' : g.TopReg S0') (D1 : g.RegH S0 A1 S1 ph1) (D2 : g.RegH S0' A2 S2 ph2)
    (o1 : g.Owned A1 S1 z) (o2 : g.Owned A2 S2 z) : S0 = S0' ∧ A1 = A2 ∧ S1 = S2 := by
  have d1 := regH_down D1
  have d2 := regH_down D2
  have z1 : S0 z := (d1.inv (RegInv.top h)).2 z o1.1
  have z2 : S0' z := (d2.inv (RegInv.top h')).2 z o2.1
  have e : S0 = S0' := top_eq h h' z1 z2
  subst e
  have I1 : g.RegInv A1 S1 := D1.inv h
  have I2 : g.RegInv A2 S2 := D2.inv h
  refine ⟨rfl, ?_⟩
  rcases down_chain d1 d2 o1.1 o2.1 (RegInv.top h) with d | d
  · cases d with
    | refl => exact ⟨rfl, rfl⟩
    | step c d' =>
      obtain ⟨hIc, _⟩ := childInv I1 c
      exact absurd ⟨_, c, (d'.inv hIc).2 z o2.1⟩ o1.2
  · cases d with
    | refl => exact ⟨rfl, rfl⟩
    | step c d' =>
      obtain ⟨hIc, _⟩ := childInv I2 c
      exact absurd ⟨_, c, (d'.inv hIc).2 z o1.1⟩ o2.2

theorem child_mem {A S S' : Nat → Prop} (c : g.ChildOf A S S') : ∃ z, S' z := by
  obtain ⟨c0, _, e, _⟩ := c
  exact ⟨c0, (e c0).2 ⟨Reach.refl, Reach.refl⟩⟩

theorem ph_aux {A0 P A0' P' S : Nat → Prop} {p p' : Nat} (I0 : g.RegInv A0 P) (I0' : g.RegInv A0' P')
    (hq : g.IsMin P p) (hq' : g.IsMin P' p') (hch : g.ChildOf A0 P S) (hch' : g.ChildOf A0' P' S)
    (d : g.Down A0 P A0' P') : p = p' := by
  cases d with
  | refl => exact g.isMin_unique hq hq'
  | @step _ _ Sc _ _ c d' =>
    exfalso
    obtain ⟨hIc, subc⟩ := childInv I0 c
    obtain ⟨_, subP⟩ := d'.inv hIc
    obtain ⟨_, subS'⟩ := childInv I0' hch'
    obtain ⟨z, zS⟩ := child_mem hch
    have zc : Sc z := subP z (subS' z zS)
    have eq := child_eq hch c zS zc
    have l1 := I0'.child_count_lt hch'
    have l2 : countP P' g.verts ≤ countP Sc g.verts :=
      countP_mono_mem g.verts (fun x _ h => subP x h)
    have l3 : countP Sc g.verts ≤ countP S g.verts :=
      countP_mono_mem g.verts (fun x _ h => (eq x).2 h)
    omega

theorem none_some {S0 A S : Nat → Prop} {p : Nat} (hT : g.TopReg S0) (D1 : g.RegH S0 A S none)
    (D2 : g.RegH S0 A S (some p)) : False := by
  obtain ⟨_, eS⟩ := D1.eq_top
  obtain ⟨A0, P, ph0, D', hq, hch, _⟩ := D2.parent_data
  have I0 : g.RegInv A0 P := D'.inv hT
  have l1 := I0.child_count_lt hch
  obtain ⟨_, subP⟩ := (regH_down D').inv (RegInv.top hT)
  have l2 : countP P g.verts ≤ countP S g.verts :=
    countP_mono_mem g.verts (fun x _ h => eS ▸ subP x h)
  omega

/-- The parent header of a region is determined. -/
theorem regH_ph_unique {S0 A S : Nat → Prop} {ph1 ph2 : Option Nat} (hT : g.TopReg S0)
    (D1 : g.RegH S0 A S ph1) (D2 : g.RegH S0 A S ph2) : ph1 = ph2 := by
  cases ph1 with
  | none =>
    cases ph2 with
    | none => rfl
    | some p => exact (none_some hT D1 D2).elim
  | some p =>
    cases ph2 with
    | none => exact (none_some hT D2 D1).elim
    | some p' =>
      obtain ⟨A0, P, ph0, D', hq, hch, _⟩ := D1.parent_data
      obtain ⟨A0', P', ph0', D'', hq', hch', _⟩ := D2.parent_data
      have I0 : g.RegInv A0 P := D'.inv hT
      have I0' : g.RegInv A0' P' := D''.inv hT
      obtain ⟨_, subP⟩ := childInv I0 hch
      obtain ⟨_, subP'⟩ := childInv I0' hch'
      obtain ⟨z, zS⟩ := child_mem hch
      rcases down_chain (regH_down D') (regH_down D'') (subP z zS) (subP' z zS) (RegInv.top hT) with d | d
      · rw [ph_aux I0 I0' hq hq' hch hch' d]
      · rw [ph_aux I0' I0 hq' hq hch' hch d]

theorem hdr_owned {S0 A S : Nat → Prop} {ph : Option Nat} {q : Nat} (hT : g.TopReg S0)
    (D : g.RegH S0 A S ph) (hq : g.IsMin S q) : g.Owned A S q :=
  (D.inv hT).entry_owned ((D.inv hT).hdr_entry hq)

/-- **The Steensgaard parent relation is functional.** -/
theorem steenPar_unique {z : Nat} {p p' : Option Nat} (h : g.SteenPar z p) (h' : g.SteenPar z p') :
    p = p' := by
  rcases h with ⟨S0, A, S, ph, q, hT, D, hq, ho, c⟩ | ⟨nr, e⟩
  · rcases h' with ⟨S0', A', S', ph', q', hT', D', hq', ho', c'⟩ | ⟨nr', e'⟩
    · obtain ⟨e0, eA, eS⟩ := owned_unique hT hT' D D' ho ho'
      subst e0
      subst eA
      subst eS
      have qq : q = q' := g.isMin_unique hq hq'
      have pp : ph = ph' := regH_ph_unique hT D D'
      subst qq
      subst pp
      rcases c with ⟨n1, e1⟩ | ⟨n1, e1⟩ <;> rcases c' with ⟨n2, e2⟩ | ⟨n2, e2⟩
      · rw [e1, e2]
      · exact absurd n2 n1
      · exact absurd n1 n2
      · rw [e1, e2]
    · exact absurd ⟨S0, A, S, ph, hT, D, ho.1⟩ nr'
  · rcases h' with ⟨S0', A', S', ph', q', hT', D', hq', ho', c'⟩ | ⟨nr', e'⟩
    · exact absurd ⟨S0', A', S', ph', hT', D', ho'.1⟩ nr
    · rw [e, e']

/-- **The Steensgaard type relation is functional.** -/
theorem stTyp_unique {v t t' : Nat} (h : g.StTyp v t) (h' : g.StTyp v t') : t = t' := by
  rcases h with ⟨S0, A, S, ph, hT, D, hq, c⟩ | ⟨S0, A, S, ph, q, hT, D, hq, ho, nq, c⟩ | ⟨nr, e⟩
  · rcases h' with ⟨S0', A', S', ph', hT', D', hq', c'⟩ | ⟨S0', A', S', ph', q', hT', D', hq', ho', nq', c'⟩ | ⟨nr', e'⟩
    · obtain ⟨e0, eA, eS⟩ := owned_unique hT hT' D D' (hdr_owned hT D hq) (hdr_owned hT' D' hq')
      subst e0
      subst eA
      subst eS
      rcases c with ⟨⟨e1, he1, ne1⟩, e1'⟩ | ⟨all1, ⟨w1, hw1, nw1⟩, e1'⟩ | ⟨one1, e1'⟩ <;>
        rcases c' with ⟨⟨e2, he2, ne2⟩, e2'⟩ | ⟨all2, ⟨w2, hw2, nw2⟩, e2'⟩ | ⟨one2, e2'⟩
      · rw [e1', e2']
      · exact absurd (all2 e1 he1) ne1
      · exact absurd (one2 e1 he1.1) ne1
      · exact absurd (all1 e2 he2) ne2
      · rw [e1', e2']
      · exact absurd (one2 w1 hw1) nw1
      · exact absurd (one1 e2 he2.1) ne2
      · exact absurd (one1 w2 hw2) nw2
      · rw [e1', e2']
    · obtain ⟨e0, eA, eS⟩ := owned_unique hT hT' D D' (hdr_owned hT D hq) ho'
      subst e0
      subst eA
      subst eS
      exact absurd (g.isMin_unique hq hq') nq'
    · exact absurd ⟨S0, A, S, ph, hT, D, hq.1⟩ nr'
  · rcases h' with ⟨S0', A', S', ph', hT', D', hq', c'⟩ | ⟨S0', A', S', ph', q', hT', D', hq', ho', nq', c'⟩ | ⟨nr', e'⟩
    · obtain ⟨e0, eA, eS⟩ := owned_unique hT hT' D D' ho (hdr_owned hT' D' hq')
      subst e0
      subst eA
      subst eS
      exact absurd (g.isMin_unique hq hq').symm nq
    · obtain ⟨e0, eA, eS⟩ := owned_unique hT hT' D D' ho ho'
      subst e0
      subst eA
      subst eS
      have qq : q = q' := g.isMin_unique hq hq'
      subst qq
      rcases c with ⟨n1, e1⟩ | ⟨n1, e1⟩ <;> rcases c' with ⟨n2, e2⟩ | ⟨n2, e2⟩
      · rw [e1, e2]
      · exact absurd n1 n2
      · exact absurd n2 n1
      · rw [e1, e2]
    · exact absurd ⟨S0, A, S, ph, hT, D, ho.1⟩ nr'
  · rcases h' with ⟨S0', A', S', ph', hT', D', hq', c'⟩ | ⟨S0', A', S', ph', q', hT', D', hq', ho', nq', c'⟩ | ⟨nr', e'⟩
    · exact absurd ⟨S0', A', S', ph', hT', D', hq'.1⟩ nr
    · exact absurd ⟨S0', A', S', ph', hT', D', ho'.1⟩ nr
    · rw [e, e']

/-- **The Steensgaard arrays exist** (so the hypotheses of `sgl_conversion_correct` are satisfiable and
determine `par0`, `styp` on the whole graph). -/
theorem steen_arrays_exist (g : SglCtx) :
    ∃ (par0 : Nat → Option Nat) (styp : Nat → Nat),
      (∀ z p, g.SteenPar z p → par0 z = p) ∧ (∀ v t, g.StTyp v t → styp v = t) := by
  refine ⟨fun z => Classical.choose (steenPar_exists (g := g) z),
    fun v => Classical.choose (stTyp_total (g := g) v), fun z p h => ?_, fun v t h => ?_⟩
  · exact steenPar_unique (Classical.choose_spec (steenPar_exists (g := g) z)) h
  · exact stTyp_unique (Classical.choose_spec (stTyp_total (g := g) v)) h

end SglCtx

end LNF.Irreducible
