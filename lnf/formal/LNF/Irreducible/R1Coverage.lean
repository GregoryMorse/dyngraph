module

public import LNF.Irreducible.RestructureIns

public section

/-! Phase-1 coverage, case analysis (`irred:thm:r1cov`).

For a tree-adopting insertion `(x,y)` and a stage `h ∈ T'(y) \ {y}` whose value differs, either
`h` is collected by one of the Phase-1 symptoms (A1 record source moved inside, B broken header
link, with their collected tree paths), or the configuration is the *pure new seed*: an edge
`(a,h)` whose source enters `T'(h)` from outside `T(h)`.  The collected set modelled here omits
symptom A2, so coverage is proved against a subset of what Phase 1 collects. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Ancestry on the augmented jungle: the virtual root `none` is an ancestor of every vertex; real
vertices read ancestry off the intervals. -/
@[expose] def AncO (J : NJungle Nat) (a b : Option Nat) : Prop :=
  a = none ∨ (J.pre a ≤ J.pre b ∧ J.post b ≤ J.post a)

theorem ancO_refl (J : NJungle Nat) (a : Option Nat) : AncO J a a :=
  Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩

theorem ancO_trans {J : NJungle Nat} {a b c : Option Nat} (ab : AncO J a b) (bc : AncO J b c) :
    AncO J a c := by
  by_cases ha : a = none
  · exact Or.inl ha
  · rcases ab with h | ab
    · exact absurd h ha
    · rcases bc with rfl | bc
      · exfalso
        cases a with
        | none => exact ha rfl
        | some a' =>
          have h1 := J.root_left a'
          have h2 := J.interval_valid none
          have := ab.1
          omega
      · exact Or.inr ⟨Nat.le_trans ab.1 bc.1, Nat.le_trans bc.2 ab.2⟩

theorem ancO_antisymm {J : NJungle Nat} {a b : Option Nat} (ab : AncO J a b) (ba : AncO J b a) :
    a = b := by
  have h2 := J.interval_valid none
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b' =>
      rcases ba with h | ba
      · cases h
      · have := J.root_left b'; have := ba.1; omega
  | some a' =>
    cases b with
    | none =>
      rcases ab with h | ab
      · cases h
      · have := J.root_left a'; have := ab.1; omega
    | some b' =>
      rcases ab with h | ab
      · cases h
      · rcases ba with h | ba
        · cases h
        · exact J.pre_injective _ _ (Nat.le_antisymm ab.1 ba.1)

theorem ancO_some {J : NJungle Nat} {a b : Nat} : AncO J (some a) (some b) ↔ J.Anc a b := by
  rw [ancestor_iff_interval']
  constructor
  · rintro (h | h)
    · cases h
    · exact h
  · exact Or.inr

theorem ancO_none (J : NJungle Nat) (v : Nat) : AncO J none (some v) := Or.inl rfl

theorem ancO_comparable (J : NJungle Nat) {a b v : Option Nat} (av : AncO J a v) (bv : AncO J b v) :
    AncO J a b ∨ AncO J b a := by
  rcases av with rfl | av
  · exact Or.inl (Or.inl rfl)
  · rcases bv with rfl | bv
    · exact Or.inr (Or.inl rfl)
    · have vv := J.interval_valid v
      rcases J.interval_laminar a b with c1 | c2 | c3 | c4
      · exact Or.inl (Or.inr c1)
      · exact Or.inr (Or.inr c2)
      · have := av.2; have := bv.1; omega
      · have := bv.2; have := av.1; omega

theorem anc_comparable (J : NJungle Nat) {a b v : Nat} (av : J.Anc a v) (bv : J.Anc b v) :
    J.Anc a b ∨ J.Anc b a := by
  rcases ancO_comparable J (ancO_some.mpr av) (ancO_some.mpr bv) with h | h
  · exact Or.inl (ancO_some.mp h)
  · exact Or.inr (ancO_some.mp h)

/-- `c` is the nearest common ancestor of `a` and `b` (possibly the virtual root). -/
@[expose] def NcaO (J : NJungle Nat) (c : Option Nat) (a b : Nat) : Prop :=
  AncO J c (some a) ∧ AncO J c (some b) ∧
    ∀ d, AncO J d (some a) → AncO J d (some b) → AncO J d c

theorem nca_existsO (J : NJungle Nat) (a b : Nat) : ∃ c, NcaO J c a b := by
  have main : ∀ n (c : Option Nat), J.pre (some a) - J.pre c = n →
      AncO J c (some a) → AncO J c (some b) → ∃ c', NcaO J c' a b := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro c hn ca cb
      by_cases done : ∀ d, AncO J d (some a) → AncO J d (some b) → AncO J d c
      · exact ⟨c, ca, cb, done⟩
      · obtain ⟨d, da, db, ndc⟩ : ∃ d, AncO J d (some a) ∧ AncO J d (some b) ∧ ¬ AncO J d c :=
          Classical.byContradiction fun nn => done fun d da db =>
            Classical.byContradiction fun nd => nn ⟨d, da, db, nd⟩
        rcases ancO_comparable J da ca with dc | cd
        · exact absurd dc ndc
        · have hlt : J.pre c < J.pre d := by
            rcases cd with rfl | cd
            · cases d with
              | none => exact absurd (ancO_refl J none) ndc
              | some d' =>
                have h1 := J.root_left d'
                have h2 := J.interval_valid none
                omega
            · have le := cd.1
              have ne : J.pre c ≠ J.pre d := by
                intro e
                have := J.pre_injective _ _ e
                subst this
                exact ndc (ancO_refl J _)
              omega
          have lea : J.pre d ≤ J.pre (some a) := by
            rcases da with rfl | da
            · have h1 := J.root_left a
              have h2 := J.interval_valid none
              omega
            · exact da.1
          have lec : J.pre c ≤ J.pre (some a) := by
            rcases ca with rfl | ca
            · have h1 := J.root_left a
              have h2 := J.interval_valid none
              omega
            · exact ca.1
          exact ih (J.pre (some a) - J.pre d) (by omega) d rfl da db
  exact main _ none rfl (ancO_none J a) (ancO_none J b)

section
variable {C C' : NConf Nat} {x y : Nat}

/-- A member of `T(h)` that leaves `T'(h)` lies in `T'(y)`. -/
theorem InsUpdate.leaver_scanned (U : InsUpdate C C' x y) {h u : Nat} (hu : C.jungle.Anc h u)
    (nu : ¬ C'.jungle.Anc h u) : C'.jungle.Anc y u := by
  induction hu with
  | refl => exact absurd (ancestor_refl' C'.jungle h) nu
  | @tail b c _ e ih =>
    have e0 : C.jungle.parent c = some b := e
    by_cases same : C'.jungle.parent c = C.jungle.parent c
    · have e1 : C'.jungle.parent c = some b := by rw [same]; exact e0
      have nb : ¬ C'.jungle.Anc h b := fun hb => nu (Reach.tail hb e1)
      exact Reach.tail (ih nb) e1
    · exact U.d3 c same

/-- A member of the body that leaves it forces a transitive member outside `T'(h)`. -/
theorem InsUpdate.shrink (U : InsUpdate C C' x y) {h v : Nat}
    (lb : LocalBody C.edge (C.jungle.Anc h) h v) (nlb : ¬ LocalBody C'.edge (C'.jungle.Anc h) h v) :
    ∃ v', LocalBody C.edge (C.jungle.Anc h) h v' ∧ v' ≠ h ∧ ¬ C'.jungle.Anc h v' := by
  refine Classical.byContradiction fun none => ?_
  have all : ∀ v', LocalBody C.edge (C.jungle.Anc h) h v' → C'.jungle.Anc h v' := by
    intro v' lb'
    by_cases e : v' = h
    · rw [e]; exact ancestor_refl' C'.jungle h
    · exact Classical.byContradiction fun nv => none ⟨v', lb', e, nv⟩
  have claim : ∀ b, Reach (inside C.edge (C.jungle.Anc h)) v b →
      LocalBody C.edge (C.jungle.Anc h) h b →
      Reach (inside C'.edge (C'.jungle.Anc h)) v b := by
    intro b rb
    induction rb with
    | refl => intro _; exact Reach.refl
    | @tail b' b rb' e ih =>
      intro lbb
      have lb' : LocalBody C.edge (C.jungle.Anc h) h b' :=
        ⟨e.1, reach_trans (Reach.tail Reach.refl e) lbb.2⟩
      exact Reach.tail (ih lb') ⟨all b' lb', all b lbb, (U.edge' b' b).mpr (Or.inl e.2.2)⟩
  exact nlb ⟨all v lb, claim h lb.2 ⟨ancestor_refl' C.jungle h, Reach.refl⟩⟩

/-- Edges inside `T'(h)` are old edges when `y ∉ T'(h)`. -/
theorem InsUpdate.old_edge (U : InsUpdate C C' x y) {h a b : Nat} (ny : ¬ C'.jungle.Anc h y)
    (e : C'.edge a b) (pb : C'.jungle.Anc h b) : C.edge a b := by
  rcases (U.edge' a b).mp e with e | ⟨_, rfl⟩
  · exact e
  · exact absurd pb ny

/-- Growth of the body: a crossing edge from outside the old body into it. -/
theorem InsUpdate.grow (U : InsUpdate C C' x y) {h w : Nat}
    (lb : LocalBody C'.edge (C'.jungle.Anc h) h w) (nlb : ¬ LocalBody C.edge (C.jungle.Anc h) h w) :
    ∃ a b, ¬ LocalBody C.edge (C.jungle.Anc h) h a ∧ LocalBody C.edge (C.jungle.Anc h) h b ∧
      inside C'.edge (C'.jungle.Anc h) a b ∧ Reach (inside C'.edge (C'.jungle.Anc h)) b h := by
  have main : ∀ t, Reach (inside C'.edge (C'.jungle.Anc h)) w t →
      Reach (inside C'.edge (C'.jungle.Anc h)) t h →
      LocalBody C.edge (C.jungle.Anc h) h t →
      ∃ a b, ¬ LocalBody C.edge (C.jungle.Anc h) h a ∧ LocalBody C.edge (C.jungle.Anc h) h b ∧
        inside C'.edge (C'.jungle.Anc h) a b ∧ Reach (inside C'.edge (C'.jungle.Anc h)) b h := by
    intro t r
    induction r with
    | refl => intro _ lt; exact absurd lt nlb
    | @tail z t' rz e ih =>
      intro th lt
      by_cases lz : LocalBody C.edge (C.jungle.Anc h) h z
      · exact ih (reach_trans (Reach.tail Reach.refl e) th) lz
      · exact ⟨z, t', lz, lt, e, th⟩
  exact main h lb.2 Reach.refl ⟨ancestor_refl' C.jungle h, Reach.refl⟩

end

/-- Case (iii): the body grows through an old member `b ≠ h`. -/
@[expose] def Case3 (C C' : NConf Nat) (h : Nat) : Prop :=
  ∃ a b, b ≠ h ∧ LocalBody C.edge (C.jungle.Anc h) h b ∧
    ¬ LocalBody C.edge (C.jungle.Anc h) h a ∧ C'.edge a b ∧
    C'.jungle.Anc h a ∧ C'.jungle.Anc h b

/-- The pure new seed: an edge into `h` whose source enters `T'(h)` from outside `T(h)`. -/
@[expose] def PureSeed (C C' : NConf Nat) (h : Nat) : Prop :=
  ∃ a, C.edge a h ∧ C'.jungle.Anc h a ∧ ¬ C.jungle.Anc h a

/-- Case (i): some transitive member of `h` ends outside `T'(h)`. -/
@[expose] def Case1 (C C' : NConf Nat) (h : Nat) : Prop :=
  ∃ v, LocalBody C.edge (C.jungle.Anc h) h v ∧ v ≠ h ∧ ¬ C'.jungle.Anc h v

/-- Case (ii): some record source of `h` ends inside `T'(h)`. -/
@[expose] def Case2 (C C' : NConf Nat) (h : Nat) : Prop :=
  ∃ w u, Records C.edge (C.jungle.Anc h) h w u ∧ C'.jungle.Anc h w

/-- The value of stage `h` differs between the two configurations. -/
@[expose] def Differs (C C' : NConf Nat) (h : Nat) : Prop :=
  (∃ v, ¬ (LocalBody C.edge (C.jungle.Anc h) h v ↔ LocalBody C'.edge (C'.jungle.Anc h) h v)) ∨
  (∃ w u, ¬ (Records C.edge (C.jungle.Anc h) h w u ↔ Records C'.edge (C'.jungle.Anc h) h w u))

/-- Phase 1 collects `h`: a scanned vertex `k ∈ T'(y)` shows symptom A1 (a pre-state record source
now inside `T'(k)`, collecting `k` and the source) or B (a broken header link, collecting `k`, its
header and both tree paths to their nearest common ancestor). -/
@[expose] def Collected (C C' : NConf Nat) (K : CState) (y h : Nat) : Prop :=
  ∃ k, C'.jungle.Anc y k ∧
    ((∃ w v, Records C.edge (C.jungle.Anc k) k w v ∧ C'.jungle.Anc k w ∧ (h = k ∨ h = w)) ∨
     (∃ p, K.hdr k = some p ∧ ¬ C'.jungle.Anc p k ∧ ∃ c, NcaO C'.jungle c k p ∧
        ((C'.jungle.Anc h k ∧ AncO C'.jungle c (some h)) ∨
         (C'.jungle.Anc h p ∧ AncO C'.jungle c (some h)))))

/-- The contract linking the maintained header map `K` with the pre-state configuration. -/
structure R1Ctx (C C' : NConf Nat) (K : CState) (O : List Nat) (x y : Nat) : Prop where
  upd : InsUpdate C C' x y
  edgeO : ∀ a b, C.edge a b → a ∈ O ∧ b ∈ O
  hdrAnc : ∀ v p, K.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O
  tb : ∀ h u, h ∈ O → u ∈ O → (Chain K u h ↔ LocalBody C.edge (C.jungle.Anc h) h u)

section
variable {C C' : NConf Nat} {K : CState} {O : List Nat} {x y : Nat}

theorem body_mem_O (R : R1Ctx C C' K O x y) {h v : Nat}
    (lb : LocalBody C.edge (C.jungle.Anc h) h v) (hO : h ∈ O) : v ∈ O := by
  by_cases e : v = h
  · rw [e]; exact hO
  · have := lb.2
    have key : ∀ b, Reach (inside C.edge (C.jungle.Anc h)) v b → b ≠ v → v ∈ O := by
      intro b r
      induction r with
      | refl => intro ne; exact absurd rfl ne
      | @tail b' b rb e2 ih =>
        intro _
        by_cases bv : b' = v
        · rw [← bv]; exact (R.edgeO _ _ e2.2.2).1
        · exact ih bv
    by_cases hv : h = v
    · exact absurd hv.symm e
    · exact key h this hv

/-- Chain walk: a broken header link inside the chain collects `h`. -/
theorem chain_collected (R : R1Ctx C C' K O x y) {u h : Nat} (ch : Chain K u h) :
    h ∈ O → C'.jungle.Anc y h → u ∈ O → ¬ C'.jungle.Anc h u → Collected C C' K y h := by
  induction ch with
  | refl _ => intro _ _ _ nu; exact absurd (ancestor_refl' C'.jungle _) nu
  | @step u p h e rest ih =>
    intro hO yh uO nu
    obtain ⟨_, _, pO⟩ := R.hdrAnc u p e
    by_cases hp : C'.jungle.Anc h p
    · -- the link `u → p` straddles: `u` leaves, `p` stays
      have chu : Chain K u h := Chain.step e rest
      have lbu := (R.tb h u hO uO).mp chu
      have yu : C'.jungle.Anc y u := R.upd.leaver_scanned lbu.1 nu
      have npu : ¬ C'.jungle.Anc p u := fun pu => nu (ancestor_trans' hp pu)
      obtain ⟨c, nca⟩ := nca_existsO C'.jungle u p
      have ch_h : AncO C'.jungle c (some h) := by
        rcases ancO_comparable C'.jungle nca.2.1 (ancO_some.mpr hp) with ch | hc
        · exact ch
        · exact absurd (ancO_some.mp (ancO_trans hc nca.1)) nu
      exact ⟨u, yu, Or.inr ⟨p, e, npu, c, nca, Or.inr ⟨hp, ch_h⟩⟩⟩
    · exact ih hO yh pO hp

/-- Case (i) is collected. -/
theorem case1_collected (R : R1Ctx C C' K O x y) {h : Nat} (hO : h ∈ O)
    (yh : C'.jungle.Anc y h) (c1 : Case1 C C' h) : Collected C C' K y h := by
  obtain ⟨v, lb, _, nv⟩ := c1
  have vO := body_mem_O R lb hO
  exact chain_collected R ((R.tb h v hO vO).mpr lb) hO yh vO nv

/-- Case (ii) is collected (symptom A1 at `h` itself). -/
theorem case2_collected {h : Nat} (yh : C'.jungle.Anc y h) (c2 : Case2 C C' h) :
    Collected C C' K y h := by
  obtain ⟨w, u, r, hw⟩ := c2
  exact ⟨h, yh, Or.inl ⟨w, u, r, hw, Or.inl rfl⟩⟩

/-- Case (iii) is collected (symptom A1 at `h` with the pre-existing record `(a,b)`). -/
theorem case3_collected (R : R1Ctx C C' K O x y) {h : Nat} (yh : C'.jungle.Anc y h)
    (ny : ¬ C'.jungle.Anc h y) (c3 : Case3 C C' h) : Collected C C' K y h := by
  obtain ⟨a, b, bh, lb, na, e, pa, pb⟩ := c3
  have e0 : C.edge a b := R.upd.old_edge ny e pb
  have nA : ¬ C.jungle.Anc h a := fun pa0 => na ⟨pa0, reach_trans (Reach.tail Reach.refl ⟨pa0, lb.1, e0⟩) lb.2⟩
  exact ⟨h, yh, Or.inl ⟨a, b, ⟨lb, bh, e0, nA⟩, pa, Or.inl rfl⟩⟩

/-- Growth is case (iii) or the pure new seed. -/
theorem grow_cases (R : R1Ctx C C' K O x y) {h w : Nat} (ny : ¬ C'.jungle.Anc h y)
    (lb : LocalBody C'.edge (C'.jungle.Anc h) h w) (nlb : ¬ LocalBody C.edge (C.jungle.Anc h) h w) :
    Case3 C C' h ∨ PureSeed C C' h := by
  obtain ⟨a, b, na, lbb, ins, rb⟩ := R.upd.grow lb nlb
  have e0 : C.edge a b := R.upd.old_edge ny ins.2.2 ins.2.1
  by_cases bh : b = h
  · right
    subst bh
    exact ⟨a, e0, ins.1, fun pa0 => na ⟨pa0, Reach.tail Reach.refl ⟨pa0, lbb.1, e0⟩⟩⟩
  · exact Or.inl ⟨a, b, bh, lbb, na, ins.2.2, ins.1, ins.2.1⟩

/-- Phase-1 coverage: if the value of `h ∈ T'(y) \ {y}` differs, `h` is collected, or the
configuration is the pure new seed. -/
theorem r1_coverage (R : R1Ctx C C' K O x y) {h : Nat} (hO : h ∈ O) (hy : h ≠ y)
    (yh : C'.jungle.Anc y h) (d : Differs C C' h) :
    Collected C C' K y h ∨ PureSeed C C' h := by
  have ny : ¬ C'.jungle.Anc h y := fun hy' => hy (ancestor_antisymm' hy' yh)
  have grow : ∀ w, LocalBody C'.edge (C'.jungle.Anc h) h w →
      ¬ LocalBody C.edge (C.jungle.Anc h) h w → Collected C C' K y h ∨ PureSeed C C' h := by
    intro w lb nlb
    rcases grow_cases R ny lb nlb with c | c
    · exact Or.inl (case3_collected R yh ny c)
    · exact Or.inr c
  have hh : C'.jungle.Anc h h := ancestor_refl' C'.jungle h
  rcases d with ⟨v, nv⟩ | ⟨w, u, nr⟩
  · by_cases l : LocalBody C.edge (C.jungle.Anc h) h v
    · have l' : ¬ LocalBody C'.edge (C'.jungle.Anc h) h v := fun l' => nv ⟨fun _ => l', fun _ => l⟩
      exact Or.inl (case1_collected R hO yh (R.upd.shrink l l'))
    · have l' : LocalBody C'.edge (C'.jungle.Anc h) h v := by
        refine Classical.byContradiction fun l' => nv ⟨fun q => absurd q l, fun q => absurd q l'⟩
      exact grow v l' l
  · by_cases r : Records C.edge (C.jungle.Anc h) h w u
    · have r' : ¬ Records C'.edge (C'.jungle.Anc h) h w u := fun r' => nr ⟨fun _ => r', fun _ => r⟩
      by_cases pw : C'.jungle.Anc h w
      · exact Or.inl (case2_collected yh ⟨w, u, r, pw⟩)
      · have lbu : ¬ LocalBody C'.edge (C'.jungle.Anc h) h u := fun l' =>
          r' ⟨l', r.2.1, (R.upd.edge' w u).mpr (Or.inl r.2.2.1), pw⟩
        exact Or.inl (case1_collected R hO yh (R.upd.shrink r.1 lbu))
    · have r' : Records C'.edge (C'.jungle.Anc h) h w u := by
        refine Classical.byContradiction fun r' => nr ⟨fun q => absurd q r, fun q => absurd q r'⟩
      obtain ⟨lbu', une, e', npw⟩ := r'
      by_cases lbu : LocalBody C.edge (C.jungle.Anc h) h u
      · have e0 : C.edge w u := R.upd.old_edge ny e' lbu'.1
        by_cases pw0 : C.jungle.Anc h w
        · have lw : LocalBody C.edge (C.jungle.Anc h) h w :=
            ⟨pw0, reach_trans (Reach.tail Reach.refl ⟨pw0, lbu.1, e0⟩) lbu.2⟩
          have wh : w ≠ h := fun q => npw (q ▸ hh)
          exact Or.inl (case1_collected R hO yh ⟨w, lw, wh, npw⟩)
        · exact absurd ⟨lbu, une, e0, pw0⟩ r
      · exact grow u lbu' lbu
end

end LNF.Irreducible
