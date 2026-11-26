module

public import LNF.Irreducible.SccCore
import LNF.Irreducible.ForestInvariants

public section

/-! `propagateIrreducible` (`irred:alg:propagate`, `irred:inline:propagation_program`) as a
fuel-bounded program on the maintained record/type state, and its exactness on a forward-edge
insertion (`irred:thm:forward` (iii)).

`MState.ent h v w` reads `w ∈ loopEntries[h][v]`; `typ` is the type slot.  `loopCounts` is the
`countP` of `typ`, so it follows the type slot.  The header map is read-only here. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- Maintained loop types and re-entry records. -/
structure MState where
  typ : Nat → LoopType
  ent : Nat → Nat → Nat → Prop

/-- `mark h IRREDUCIBLE`. -/
@[expose] def markIrr (ms : MState) (h : Nat) : MState :=
  { ms with typ := fun u => if u = h then .irreducible else ms.typ u }

/-- Write `(v,w)` at `h` and copy the inner records of `v` whose predecessor leaves `T(h)`. -/
@[expose] def addRecs (anc : Nat → Nat → Bool) (src ms : MState) (h v w : Nat) : MState :=
  { ms with ent := fun h' e f =>
      ms.ent h' e f ∨ (h' = h ∧ ((e = v ∧ f = w) ∨ (src.ent v e f ∧ anc h f = false))) }

/-- `addRecs` only ever touches `ent` at `h` itself; every other header's dictionary is
untouched (the records-side analogue of locality, needed to connect this per-step write to
`rec_aff`'s configuration-level characterization for `thm:o2o3`'s back/cross case). -/
theorem addRecs_frame (anc : Nat → Nat → Bool) (src ms : MState) (h v w h' e f : Nat)
    (ne : h' ≠ h) : (addRecs anc src ms h v w).ent h' e f ↔ ms.ent h' e f := by
  unfold addRecs
  simp [ne]

/-- Exact pointwise content of `addRecs`'s own header `h`: the original entry, the specific new
pair `(v,w)`, or an inherited copy of one of `v`'s own entries (in `src`) whose predecessor
leaves `T(h)`. -/
theorem addRecs_at (anc : Nat → Nat → Bool) (src ms : MState) (h v w e f : Nat) :
    (addRecs anc src ms h v w).ent h e f ↔
      ms.ent h e f ∨ (e = v ∧ f = w) ∨ (src.ent v e f ∧ anc h f = false) := by
  unfold addRecs
  simp

/-- `addRecs` never touches the type slots. -/
theorem addRecs_typ (anc : Nat → Nat → Bool) (src ms : MState) (h v w : Nat) :
    (addRecs anc src ms h v w).typ = ms.typ := rfl

open Classical in
/-- Algorithm `propagateIrreducible(h, v, w)`; the fuel bounds the chain walk. -/
@[expose] noncomputable def propagate (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (v w : Nat) :
    Nat → Option Nat → MState → Option Nat × MState
  | 0, h, ms => (h, ms)
  | _ + 1, none, ms => (none, ms)
  | n + 1, some h, ms =>
    if anc h w = true then (some h, ms)
    else if ms.ent h v w then (some h, markIrr ms h)
    else propagate anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w)

/-- Hypotheses linking a header map `K.hdr`, the maintained state `ms0` and a configuration. -/
structure FwdSetup (C : NConf Nat) (K : CState) (O : List Nat) (x y : Nat)
    (ms0 : MState) : Prop where
  fwd : C.jungle.Anc x y
  yO : y ∈ O
  edgeO : ∀ a b, C.edge a b → b ∈ O
  hdrAnc : ∀ v p, K.hdr v = some p →
    C.jungle.Anc p v ∧ p ≠ v ∧ p ∈ O ∧ C.jungle.pre (some p) < C.jungle.pre (some v)
  antisym : ∀ u h, u ∈ O → Chain K u h → Chain K h u → u = h
  tb : ∀ h u, h ∈ O → u ∈ O → (Chain K u h ↔ LocalBody C.edge (C.jungle.Anc h) h u)
  chainAnc : ∀ u h, u ∈ O → Chain K u h → C.jungle.Anc h u
  hent : ∀ u, u ∈ O → ∀ e f, ms0.ent u e f ↔ Records C.edge (C.jungle.Anc u) u f e
  htyp : ∀ u, u ∈ O → (ms0.typ u = .irreducible ↔ ∃ e f, ms0.ent u e f)

section
variable {C : NConf Nat} {K : CState} {O : List Nat} {x y : Nat} {ms0 : MState}

theorem FwdSetup.chainO (S : FwdSetup C K O x y ms0) {u h : Nat} (uO : u ∈ O) (ch : Chain K u h) :
    h ∈ O := by
  induction ch with
  | refl _ => exact uO
  | step e _ ih => exact ih (S.hdrAnc _ _ e).2.2.1

/-- Post-state specification relative to the above-set `A` of the walk. -/
def PropSpec (C : NConf Nat) (x y : Nat) (ms0 ms ms' : MState) (A : Nat → Prop) :
    Prop :=
  (∀ u, A u →
    (∀ e f, ms'.ent u e f ↔ Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
    (ms'.typ u = .irreducible ↔
      ∃ e f, Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
    (ms'.typ u ≠ .irreducible → ms'.typ u = ms0.typ u)) ∧
  (∀ u, ¬ A u → ms'.typ u = ms.typ u ∧ ∀ e f, ms'.ent u e f ↔ ms.ent u e f)

theorem FwdSetup.unchanged (S : FwdSetup C K O x y ms0) {u : Nat} (hx : C.jungle.Anc u x)
    (e f : Nat) :
    Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e ↔
      Records C.edge (C.jungle.Anc u) u f e := by
  rw [(forward_insert_exact C x y u S.fwd).2.1 f e]
  constructor
  · rintro (r | ⟨_, _, nx, _, _⟩)
    · exact r
    · exact absurd hx nx
  · exact Or.inl

theorem FwdSetup.unchanged_of_edge (S : FwdSetup C K O x y ms0) (ex : C.edge x y) (u e f : Nat) :
    Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e ↔
      Records C.edge (C.jungle.Anc u) u f e := by
  rw [(forward_insert_exact C x y u S.fwd).2.1 f e]
  constructor
  · rintro (r | ⟨lb, une, nx, rfl, rfl⟩)
    · exact r
    · exact ⟨lb, une, ex, nx⟩
  · exact Or.inl

theorem FwdSetup.pre_lt (S : FwdSetup C K O x y ms0) {h : Nat} (ch : Chain K y h) (ne : h ≠ y) :
    C.jungle.pre (some h) < C.jungle.pre (some y) := by
  have le := anc_pre_le C.jungle (S.chainAnc y h S.yO ch)
  rcases Nat.lt_or_eq_of_le le with lt | eq
  · exact lt
  · exact absurd (Option.some.inj (C.jungle.pre_injective _ _ eq)) ne

/-- Loop invariant of `propagateIrreducible` on a forward-edge insertion. -/
theorem prop_loop (S : FwdSetup C K O x y ms0) (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ C.jungle.Anc a b)
    (μ : Nat → Nat) (hμ : ∀ v p, K.hdr v = some p → μ p < μ v) :
    ∀ (n h : Nat) (ms : MState), μ h < n → Chain K y h → h ≠ y →
      (∀ u, Chain K h u → ms.typ u = ms0.typ u ∧ ∀ e f, ms.ent u e f ↔ ms0.ent u e f) →
      (∀ e f, ms.ent y e f ↔ ms0.ent y e f) →
      PropSpec C x y ms0 ms (propagate anc K.hdr y x n (some h) ms).2 (fun u => Chain K h u) ∧
      ∀ h', (propagate anc K.hdr y x n (some h) ms).1 = some h' →
        Chain K h h' ∧ (C.jungle.Anc h' x ∨ ms0.ent h' y x) := by
  intro n
  induction n with
  | zero => intro h ms hlt; omega
  | succ n ih =>
    intro h ms hlt chy hne HA HB
    have hO : h ∈ O := S.chainO S.yO chy
    by_cases hx : anc h x = true
    · have ax : C.jungle.Anc h x := (hanc h x).mp hx
      simp only [propagate, hx, if_true]
      refine ⟨⟨fun u hu => ?_, fun u _ => ⟨rfl, fun _ _ => Iff.rfl⟩⟩, fun h' e => ?_⟩
      · have uO := S.chainO hO hu
        have axu : C.jungle.Anc u x := ancestor_trans' (S.chainAnc h u hO hu) ax
        have entEq : ∀ e f, ms.ent u e f ↔ Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e :=
          fun e f => ((HA u hu).2 e f).trans ((S.hent u uO e f).trans (S.unchanged axu e f).symm)
        refine ⟨entEq, ?_, fun ne => by rw [(HA u hu).1]⟩
        rw [(HA u hu).1, S.htyp u uO]
        constructor
        · rintro ⟨e, f, r⟩; exact ⟨e, f, (entEq e f).mp ((HA u hu).2 e f |>.mpr r)⟩
        · rintro ⟨e, f, r⟩; exact ⟨e, f, ((HA u hu).2 e f).mp ((entEq e f).mpr r)⟩
      · cases e
        exact ⟨Chain.refl h, Or.inl ax⟩
    · have nx : ¬ C.jungle.Anc h x := fun a => hx ((hanc h x).mpr a)
      have hxf : anc h x = false := by simpa using hx
      have LBy : LocalBody C.edge (C.jungle.Anc h) h y := (S.tb h y hO S.yO).mp chy
      have tgtH : ∀ e f, Records (insertEdge C.edge x y) (C.jungle.Anc h) h f e ↔
          Records C.edge (C.jungle.Anc h) h f e ∨ (f = x ∧ e = y) := by
        intro e f
        rw [(forward_insert_exact C x y h S.fwd).2.1 f e]
        constructor
        · rintro (r | ⟨_, _, _, a, b⟩)
          · exact Or.inl r
          · exact Or.inr ⟨a, b⟩
        · rintro (r | ⟨a, b⟩)
          · exact Or.inl r
          · exact Or.inr ⟨LBy, fun q => hne q.symm, nx, a, b⟩
      have newH : ∃ e f, Records (insertEdge C.edge x y) (C.jungle.Anc h) h f e :=
        ⟨y, x, (tgtH y x).mpr (Or.inr ⟨rfl, rfl⟩)⟩
      by_cases he : ms.ent h y x
      · simp only [propagate, hx, he, if_true, if_false]
        have recH : Records C.edge (C.jungle.Anc h) h x y :=
          (S.hent h hO y x).mp (((HA h (Chain.refl h)).2 y x).mp he)
        refine ⟨⟨fun u hu => ?_, fun u hu => ?_⟩, fun h' e => ?_⟩
        · have uO := S.chainO hO hu
          have entEq : ∀ e f, ms.ent u e f ↔
              Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e :=
            fun e f => ((HA u hu).2 e f).trans
              ((S.hent u uO e f).trans (S.unchanged_of_edge recH.2.2.1 u e f).symm)
          have typ0 : ms.typ u = ms0.typ u := (HA u hu).1
          have irrIff : ms0.typ u = .irreducible ↔
              ∃ e f, Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e := by
            rw [S.htyp u uO]
            constructor
            · rintro ⟨e, f, r⟩; exact ⟨e, f, (entEq e f).mp (((HA u hu).2 e f).mpr r)⟩
            · rintro ⟨e, f, r⟩; exact ⟨e, f, ((HA u hu).2 e f).mp ((entEq e f).mpr r)⟩
          by_cases uh : u = h
          · subst uh
            refine ⟨fun e f => ?_, ?_, fun ne => absurd (by simp [markIrr]) ne⟩
            · simpa [markIrr] using entEq e f
            · simp [markIrr]; exact newH
          · refine ⟨fun e f => ?_, ?_, fun ne => ?_⟩
            · simpa [markIrr, uh] using entEq e f
            · simpa [markIrr, uh, typ0] using irrIff
            · simpa [markIrr, uh, typ0] using fun _ => rfl
        · have uh : u ≠ h := fun q => hu (by rw [q]; exact Chain.refl h)
          exact ⟨by simp [markIrr, uh], fun _ _ => Iff.rfl⟩
        · cases e
          exact ⟨Chain.refl h, Or.inr (((HA h (Chain.refl h)).2 y x).mp he)⟩
      · have step_eq : propagate anc K.hdr y x (n + 1) (some h) ms =
            propagate anc K.hdr y x n (K.hdr h) (addRecs anc ms (markIrr ms h) h y x) := by
          simp [propagate, hxf, he]
        rw [step_eq]
        -- inherited copies are already present (the body of `h` contains that of `y`)
        have inherit : ∀ e f, ms.ent y e f → anc h f = false → ms.ent h e f := by
          intro e f hy hf
          have r := (S.hent y S.yO e f).mp ((HB e f).mp hy)
          obtain ⟨lb, une, ed, nyf⟩ := r
          have eO : e ∈ O := S.edgeO f e ed
          have ce : Chain K e y := (S.tb y e S.yO eO).mpr lb
          have ceh : Chain K e h := Chain.trans ce chy
          have eh : e ≠ h := by
            intro q
            rw [q] at ce
            exact hne (S.antisym y h S.yO chy ce).symm
          have lbh : LocalBody C.edge (C.jungle.Anc h) h e := (S.tb h e hO eO).mp ceh
          have nf : ¬ C.jungle.Anc h f := fun a => by
            have := (hanc h f).mpr a
            simp_all
          exact ((HA h (Chain.refl h)).2 e f).mpr ((S.hent h hO e f).mpr ⟨lbh, eh, ed, nf⟩)
        obtain ⟨ms2, hms2⟩ : ∃ m, m = addRecs anc ms (markIrr ms h) h y x := ⟨_, rfl⟩
        rw [← hms2]
        have ms2ent : ∀ u e f, ms2.ent u e f ↔
            (ms.ent u e f ∨ (u = h ∧ ((e = y ∧ f = x) ∨ (ms.ent y e f ∧ anc h f = false)))) :=
          fun u e f => by rw [hms2]; exact Iff.rfl
        have ms2typ : ∀ u, ms2.typ u = if u = h then .irreducible else ms.typ u := fun u => by rw [hms2]; rfl
        have entH : ∀ e f, ms2.ent h e f ↔
            Records (insertEdge C.edge x y) (C.jungle.Anc h) h f e := by
          intro e f
          rw [ms2ent, tgtH]
          constructor
          · rintro (r | ⟨_, (⟨a, b⟩ | ⟨r, hf⟩)⟩)
            · exact Or.inl ((S.hent h hO e f).mp (((HA h (Chain.refl h)).2 e f).mp r))
            · exact Or.inr ⟨b, a⟩
            · exact Or.inl ((S.hent h hO e f).mp (((HA h (Chain.refl h)).2 e f).mp (inherit e f r hf)))
          · rintro (r | ⟨a, b⟩)
            · exact Or.inl (((HA h (Chain.refl h)).2 e f).mpr ((S.hent h hO e f).mpr r))
            · exact Or.inr ⟨rfl, Or.inl ⟨b, a⟩⟩
        cases hh : K.hdr h with
        | none =>
          have above : ∀ u, Chain K h u → u = h := by
            intro u cu
            cases cu with
            | refl _ => rfl
            | step e _ => rw [hh] at e; cases e
          have eqr : propagate anc K.hdr y x n none ms2 = (none, ms2) := by
            cases n <;> simp [propagate]
          rw [eqr]
          refine ⟨⟨fun u hu => ?_, fun u hu => ?_⟩, fun h' e => by cases e⟩
          · have uh := above u hu
            subst uh
            refine ⟨entH, ?_, fun ne => absurd (by simp [ms2typ]) ne⟩
            rw [ms2typ]; simp; exact newH
          · have uh : u ≠ h := fun q => hu (by rw [q]; exact Chain.refl h)
            exact ⟨by simp [ms2typ, uh], fun e f => by
              rw [ms2ent]; constructor
              · rintro (r | ⟨q, _⟩); exact r; exact absurd q uh
              · exact Or.inl⟩
        | some p =>
          obtain ⟨ancp, pne, pO, plt⟩ := S.hdrAnc h p hh
          have mup := hμ h p hh
          have chp : Chain K h p := Chain.step hh (Chain.refl p)
          have chyp : Chain K y p := Chain.trans chy chp
          have prey := S.pre_lt chy hne
          have py : p ≠ y := fun q => by rw [q] at plt; omega
          have notback : ¬ Chain K p h := fun c => pne (S.antisym h p hO chp c).symm
          have hA' : ∀ u, Chain K p u → u ≠ h := fun u cu q => by rw [q] at cu; exact notback cu
          have HA2 : ∀ u, Chain K p u →
              ms2.typ u = ms0.typ u ∧ ∀ e f, ms2.ent u e f ↔ ms0.ent u e f := by
            intro u cu
            have uh := hA' u cu
            have hu := HA u (Chain.trans chp cu)
            refine ⟨by rw [ms2typ]; simp [uh, hu.1], fun e f => ?_⟩
            rw [ms2ent]
            constructor
            · rintro (r | ⟨q, _⟩)
              · exact (hu.2 e f).mp r
              · exact absurd q uh
            · exact fun r => Or.inl ((hu.2 e f).mpr r)
          have HB2 : ∀ e f, ms2.ent y e f ↔ ms0.ent y e f := by
            intro e f
            have yh : y ≠ h := fun q => hne q.symm
            rw [ms2ent]
            constructor
            · rintro (r | ⟨q, _⟩)
              · exact (HB e f).mp r
              · exact absurd q yh
            · exact fun r => Or.inl ((HB e f).mpr r)
          obtain ⟨⟨R1, R2⟩, R3⟩ := ih p ms2 (by omega) chyp py HA2 HB2
          refine ⟨⟨fun u hu => ?_, fun u hu => ?_⟩, fun h' e => ?_⟩
          · by_cases uh : u = h
            · subst uh
              have nb : ¬ Chain K p u := notback
              obtain ⟨t, en⟩ := R2 u nb
              refine ⟨fun e f => (en e f).trans (entH e f), ?_, fun ne => ?_⟩
              · rw [t, ms2typ]; simp; exact newH
              · rw [t, ms2typ] at ne; simp at ne
            · have cu : Chain K p u := by
                cases hu with
                | refl _ => exact absurd rfl uh
                | step e r => rw [hh] at e; cases e; exact r
              exact R1 u cu
          · have uh : u ≠ h := fun q => hu (by rw [q]; exact Chain.refl h)
            have ncu : ¬ Chain K p u := fun c => hu (Chain.trans chp c)
            obtain ⟨t, en⟩ := R2 u ncu
            refine ⟨by rw [t, ms2typ]; simp [uh], fun e f => ?_⟩
            rw [en e f, ms2ent]
            constructor
            · rintro (r | ⟨q, _⟩)
              · exact r
              · exact absurd q uh
            · exact Or.inl
          · obtain ⟨c1, c2⟩ := R3 h' e
            exact ⟨Chain.trans chp c1, c2⟩

/-- Vertices outside the chain of `y` keep their records. -/
theorem FwdSetup.outside_unchanged (S : FwdSetup C K O x y ms0) {u : Nat} (uO : u ∈ O)
    (out : ∀ p, K.hdr y = some p → ¬ Chain K p u) (e f : Nat) :
    Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e ↔
      Records C.edge (C.jungle.Anc u) u f e := by
  rw [(forward_insert_exact C x y u S.fwd).2.1 f e]
  constructor
  · rintro (r | ⟨lb, une, _, _, _⟩)
    · exact r
    · exfalso
      have ch : Chain K y u := (S.tb u y uO S.yO).mpr lb
      cases ch with
      | refl _ => exact une rfl
      | step hd r => exact out _ hd r
  · exact Or.inl

/-- Exactness of `propagateIrreducible(H[y], y, x)` on a forward-edge insertion: afterwards the
records are exactly those of the post-insertion graph, and a stage is `IRREDUCIBLE` iff it has a
record; other type slots are untouched. -/
theorem propagate_forward_exact (S : FwdSetup C K O x y ms0) (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ C.jungle.Anc a b)
    (μ : Nat → Nat) (hμ : ∀ v p, K.hdr v = some p → μ p < μ v) (n : Nat)
    (hn : μ y ≤ n) :
    let res := (propagate anc K.hdr y x n (K.hdr y) ms0).2
    ∀ u, u ∈ O →
      (∀ e f, res.ent u e f ↔ Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u = .irreducible ↔
        ∃ e f, Records (insertEdge C.edge x y) (C.jungle.Anc u) u f e) ∧
      (res.typ u ≠ .irreducible → res.typ u = ms0.typ u) := by
  intro res u uO
  have hres : res = (propagate anc K.hdr y x n (K.hdr y) ms0).2 := rfl
  cases hh : K.hdr y with
  | none =>
    have eqr : propagate anc K.hdr y x n none ms0 = (none, ms0) := by
      cases n <;> simp [propagate]
    have out : ∀ p, K.hdr y = some p → ¬ Chain K p u := fun p h => by rw [hh] at h; cases h
    have un := S.outside_unchanged uO out
    rw [hh, eqr] at hres
    rw [hres]
    refine ⟨fun e f => (S.hent u uO e f).trans (un e f).symm, ?_, fun ne => rfl⟩
    show ms0.typ u = _ ↔ _
    rw [S.htyp u uO]
    constructor
    · rintro ⟨e, f, r⟩; exact ⟨e, f, (un e f).mpr ((S.hent u uO e f).mp r)⟩
    · rintro ⟨e, f, r⟩; exact ⟨e, f, (S.hent u uO e f).mpr ((un e f).mp r)⟩
  | some p =>
    obtain ⟨ancp, pne, pO, plt⟩ := S.hdrAnc y p hh
    have mup := hμ y p hh
    have chyp : Chain K y p := Chain.step hh (Chain.refl p)
    obtain ⟨⟨R1, R2⟩, _⟩ := prop_loop S anc hanc μ hμ n p ms0 (by omega) chyp pne
      (fun u _ => ⟨rfl, fun _ _ => Iff.rfl⟩) (fun _ _ => Iff.rfl)
    rw [hh] at hres
    rw [hres]
    by_cases cu : Chain K p u
    · exact R1 u cu
    · have out : ∀ q, K.hdr y = some q → ¬ Chain K q u := fun q h => by
        rw [hh] at h; cases h; exact cu
      have un := S.outside_unchanged uO out
      obtain ⟨t, en⟩ := R2 u cu
      refine ⟨fun e f => (en e f).trans ((S.hent u uO e f).trans (un e f).symm), ?_, fun ne => t⟩
      rw [t, S.htyp u uO]
      constructor
      · rintro ⟨e, f, r⟩; exact ⟨e, f, (un e f).mpr ((S.hent u uO e f).mp r)⟩
      · rintro ⟨e, f, r⟩; exact ⟨e, f, (S.hent u uO e f).mpr ((un e f).mp r)⟩

end

/-- Discharging the setup from the collapse: if the maintained state is the collapse (I1), the
hypotheses of the forward-edge walk hold for the repository configuration. -/
theorem fwdSetup_of_collapse (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {x y : Nat} (fwd : C.jungle.Anc x y) (yO : y ∈ O) (ms0 : MState)
    (isK : ∀ u, ms0.typ u = (collapse (Flow.ofConfiguration C verts) O).typ u ∧
      ∀ e f, ms0.ent u e f ↔ (f, e) ∈ (collapse (Flow.ofConfiguration C verts) O).ent u) :
    FwdSetup C (collapse (Flow.ofConfiguration C verts) O) O x y ms0 := by
  obtain ⟨lam1, lam2, _, lam4⟩ := laminarity C verts edgeIn parentIn memO sort
  refine ⟨fwd, yO, fun a b e => (memO b).mpr (edgeIn a b e).2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v p e
    obtain ⟨a, b, c⟩ := lam1 v p e
    refine ⟨a, b, c, ?_⟩
    rcases Nat.lt_or_eq_of_le (anc_pre_le C.jungle a) with lt | eq
    · exact lt
    · exact absurd (Option.some.inj (C.jungle.pre_injective _ _ eq)) b
  · exact fun u h uO c1 c2 => lam4 u h uO c1 c2
  · exact fun h u hO uO => transitive_body_configuration C verts edgeIn parentIn memO sort hO uO
  · exact fun u h uO c => (lam2 u h uO c).1
  · intro u uO e f
    rw [(isK u).2 e f]
    refine ((records_exact C verts edgeIn parentIn memO sort uO).1 f e).trans ?_
    constructor
    · rintro ⟨a, b, c, d⟩; exact ⟨b, a, c, d⟩
    · rintro ⟨b, a, c, d⟩; exact ⟨a, b, c, d⟩
  · intro u uO
    rw [(isK u).1, (types_counts_exact C verts edgeIn parentIn memO sort uO).1]
    constructor
    · intro ne
      cases hl : (collapse (Flow.ofConfiguration C verts) O).ent u with
      | nil => exact absurd hl ne
      | cons p ps =>
        obtain ⟨f, e⟩ := p
        exact ⟨e, f, (isK u).2 e f |>.mpr (by rw [hl]; simp)⟩
    · rintro ⟨e, f, r⟩ empty
      have := ((isK u).2 e f).mp r
      rw [empty] at this
      simp at this

end LNF.Irreducible
