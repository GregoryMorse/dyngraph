module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3A
import LNF.Irreducible.PrefixFacts
import LNF.Irreducible.RebuildExact

public section

/-! Whole-run correctness of Phase 3 on the deletion side (`irred:thm:r4`): the maintained state
after the stages `done` is `(mixMap, bodyOf', corrOf)` of `done`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

open Classical in
/-- The construction's stage `h` writes header `h` exactly on the closure's non-stage body
representatives. -/
theorem hdr_step_claim (c : Ctx G O done h R') (u : Nat) :
    ((done ++ [h]).foldl (step G) CState.init).hdr u =
      if (u ≠ h ∧ Fact G (done.foldl (step G) CState.init) h (.b u)) then some h
      else (done.foldl (step G) CState.init).hdr u := by
  have pre := prefix_stage c
  have wf := pre.1.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G (done.foldl (step G) CState.init) h ↔
      Fact G (done.foldl (step G) CState.init) h x := closureIter_fuel_exact wf
  rw [List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  show (if ((bodyOf (closure G (done.foldl (step G) CState.init) h)).contains u && u != h) = true
      then some h else _) = _
  have key : ((bodyOf (closure G (done.foldl (step G) CState.init) h)).contains u && u != h) = true ↔
      (u ≠ h ∧ Fact G (done.foldl (step G) CState.init) h (.b u)) := by
    constructor
    · intro hb
      have := Bool.and_eq_true_iff.mp hb
      refine ⟨by simpa using this.2, ?_⟩
      have m : u ∈ bodyOf (closure G (done.foldl (step G) CState.init) h) := by simpa using this.1
      exact (hex _).mp (mem_bodyOf.mp m)
    · rintro ⟨ne, f⟩
      have m : u ∈ bodyOf (closure G (done.foldl (step G) CState.init) h) :=
        mem_bodyOf.mpr ((hex _).mpr f)
      simp [m, ne]
  by_cases hh : (u ≠ h ∧ Fact G (done.foldl (step G) CState.init) h (.b u))
  · rw [if_pos (key.mpr hh), if_pos hh]
  · rw [if_neg (fun k => hh (key.mp k)), if_neg hh]

/-- A newly claimed vertex carried no header before. -/
theorem claim_hdr_none (c : Ctx G O done h R') {u : Nat}
    (f : Fact G (done.foldl (step G) CState.init) h (.b u)) :
    (done.foldl (step G) CState.init).hdr u = none := by
  have pre := prefix_stage c
  obtain ⟨_, gd, fix, _⟩ := fact_ok c pre.1 f
  have uO : u ∈ O := by rw [c.eq]; exact List.mem_append_left _ gd
  exact (pre.2.hdr0 u uO).mpr fix

end

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h : Nat}
  {All : Nat → Prop} {sig : Nat → Option Nat}

open Classical in
/-- One stage of the maintained map: a vertex claimed by `h` points to `h` if `h` is a rebuilt
stage; every other vertex is unchanged. -/
theorem mixMap_step
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (u : Nat) :
    mixMap C C' verts Oc (done ++ [h]) All sig u =
      if (u ≠ h ∧ Fact (Flow.ofConfiguration C' verts) (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b u)) ∧ All h
      then some h else mixMap C C' verts Oc done All sig u := by
  have hs := hdr_step_claim c u
  unfold mixMap
  rw [hs]
  by_cases hc : (u ≠ h ∧ Fact (Flow.ofConfiguration C' verts) (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b u))
  · have none := claim_hdr_none c hc.2
    rw [if_pos hc, none]
    by_cases ah : All h
    · rw [if_pos ⟨hc, ah⟩]; simp [ah]
    · rw [if_neg (fun k => ah k.2)]; simp [ah]
  · rw [if_neg hc, if_neg (fun k => hc k.1)]

open Classical in
theorem bodyOf'_step
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (u : Nat) :
    bodyOf' C' verts (done ++ [h]) All u = true ↔
      (bodyOf' C' verts done All u = true ∨
        ((u ≠ h ∧ Fact (Flow.ofConfiguration C' verts) (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b u)) ∧ All h)) := by
  have hs := hdr_step_claim c u
  rw [bodyOf'_true, bodyOf'_true, hs]
  by_cases hc : (u ≠ h ∧ Fact (Flow.ofConfiguration C' verts) (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b u))
  · have none := claim_hdr_none c hc.2
    rw [if_pos hc, none]
    constructor
    · rintro ⟨w, e, aw⟩
      cases e
      exact Or.inr ⟨hc, aw⟩
    · rintro (⟨w, e, _⟩ | ⟨_, ah⟩)
      · cases e
      · exact ⟨h, rfl, ah⟩
  · rw [if_neg hc]
    constructor
    · intro x; exact Or.inl x
    · rintro (x | ⟨k, _⟩)
      · exact x
      · exact absurd k hc

theorem corrOf_step (done : List Nat) (All : Nat → Prop) (h p : Nat) :
    corrOf (done ++ [h]) All p = true ↔ (corrOf done All p = true ∨ (p = h ∧ All h)) := by
  unfold corrOf
  classical
  simp only [decide_eq_true_eq, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨(d | e), a⟩
    · exact Or.inl ⟨d, a⟩
    · subst e; exact Or.inr ⟨rfl, a⟩
  · rintro (⟨d, a⟩ | ⟨e, a⟩)
    · exact ⟨Or.inl d, a⟩
    · subst e; exact ⟨Or.inr rfl, a⟩

end

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- The Phase-3 maintained state (header map, `loopBody`, `corrected`). -/
structure P3State where
  M : Nat → Option Nat
  body : Nat → Bool
  corr : Nat → Bool

open Classical in
/-- One stage `h` with claimed set `cl`: if `h` is rebuilt (a candidate), claimed vertices point
to `h` and join the loop body and `h` becomes corrected; otherwise the state is unchanged. -/
@[expose] noncomputable def p3step (All : Nat → Prop) (cl : Nat → Prop) (h : Nat) (s : P3State) : P3State :=
  if All h then
    { M := fun u => if cl u then some h else s.M u
      body := fun u => if cl u then true else s.body u
      corr := fun p => if p = h then true else s.corr p }
  else s

open Classical in
/-- The Phase-3 run over the stage order, the claimed set of each stage being the
construction's closure on the prefix state. -/
@[expose] noncomputable def p3go (G : Flow) (All : Nat → Prop) : List Nat → List Nat → P3State → P3State
  | _, [], s => s
  | done, h :: r, s =>
    p3go G All (done ++ [h]) r
      (p3step All (fun u => u ≠ h ∧ Fact G (done.foldl (step G) CState.init) h (.b u)) h s)

/-- The state determined by the processed stages. -/
@[expose] noncomputable def p3mix (C C' : NConf Nat) (verts Oc done : List Nat)
    (All : Nat → Prop) (sig : Nat → Option Nat) : P3State :=
  { M := mixMap C C' verts Oc done All sig
    body := bodyOf' C' verts done All
    corr := corrOf done All }

theorem p3mix_nil (All : Nat → Prop) (sig : Nat → Option Nat) :
    p3mix C C' verts Oc [] All sig =
      { M := baseMap C verts Oc All sig, body := fun _ => false, corr := fun _ => false } := by
  unfold p3mix mixMap bodyOf' corrOf
  classical
  congr 1

/-- **Whole-run exactness of Phase 3 (deletion side).**  Running the stage program over the
remaining stages from the mixed state of `done` yields the mixed state of the whole order. -/
theorem p3_run_exact (good : (Flow.ofConfiguration C' verts).Good)
    (memO : ∀ v, v ∈ O ↔ v ∈ (Flow.ofConfiguration C' verts).verts)
    (sort : O.Pairwise (fun a b => (Flow.ofConfiguration C' verts).pre b <
      (Flow.ofConfiguration C' verts).pre a))
    (All : Nat → Prop) (sig : Nat → Option Nat) :
    ∀ (rest done : List Nat), O = done ++ rest →
      p3go (Flow.ofConfiguration C' verts) All done rest (p3mix C C' verts Oc done All sig) =
        p3mix C C' verts Oc O All sig := by
  intro rest
  induction rest with
  | nil => intro done e; simp [p3go]; rw [e]; simp
  | cons h r ih =>
    intro done e
    have c : Ctx (Flow.ofConfiguration C' verts) O done h r := ⟨good, memO, e, sort⟩
    simp only [p3go]
    have e' : O = (done ++ [h]) ++ r := by rw [e]; simp
    rw [← ih (done ++ [h]) e'] 
    congr 1
    unfold p3step p3mix
    by_cases ah : All h
    · rw [if_pos ah]
      congr 1
      · funext u; rw [mixMap_step c u]
        by_cases k : (u ≠ h ∧ Fact (Flow.ofConfiguration C' verts) (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b u))
        · simp [k, ah]
        · simp [k]
      · funext u
        have := bodyOf'_step (All := All) c u
        by_cases k : (u ≠ h ∧ Fact (Flow.ofConfiguration C' verts) (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b u))
        · simp only [if_pos k]; exact (this.mpr (Or.inr ⟨k, ah⟩)).symm
        · simp only [if_neg k]
          cases hb : bodyOf' C' verts done All u
          · cases hb' : bodyOf' C' verts (done ++ [h]) All u
            · rfl
            · exfalso
              rcases this.mp hb' with x | ⟨k', _⟩
              · rw [hb] at x; cases x
              · exact k k'
          · exact (this.mpr (Or.inl hb)).symm
      · funext p
        have := corrOf_step done All h p
        by_cases k : p = h
        · simp only [if_pos k]; exact (this.mpr (Or.inr ⟨k, ah⟩)).symm
        · simp only [if_neg k]
          cases hb : corrOf done All p
          · cases hb' : corrOf (done ++ [h]) All p
            · rfl
            · exfalso
              rcases this.mp hb' with x | ⟨k', _⟩
              · rw [hb] at x; cases x
              · exact k k'
          · exact (this.mpr (Or.inl hb)).symm
    · rw [if_neg ah]
      congr 1
      · funext u; rw [mixMap_step c u]; simp [ah]
      · funext u
        have := bodyOf'_step (All := All) c u
        cases hb : bodyOf' C' verts done All u
        · cases hb' : bodyOf' C' verts (done ++ [h]) All u
          · rfl
          · exfalso
            rcases this.mp hb' with x | ⟨_, a⟩
            · rw [hb] at x; cases x
            · exact ah a
        · exact (this.mpr (Or.inl hb)).symm
      · funext p
        have := corrOf_step done All h p
        cases hb : corrOf done All p
        · cases hb' : corrOf (done ++ [h]) All p
          · rfl
          · exfalso
            rcases this.mp hb' with x | ⟨_, a⟩
            · rw [hb] at x; cases x
            · exact ah a
        · exact (this.mpr (Or.inl hb)).symm

end

section
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

/-- The records the construction's stage `h` writes are the `r`-facts of the closure. -/
theorem ent_step_iff (c : Ctx G O done h R') (w u : Nat) :
    (w, u) ∈ ((done ++ [h]).foldl (step G) CState.init).ent h ↔
      Fact G (done.foldl (step G) CState.init) h (.r w u) := by
  have pre := prefix_stage c
  have wf := pre.1.wf c.good c.memO
  have hex : ∀ x, x ∈ closure G (done.foldl (step G) CState.init) h ↔
      Fact G (done.foldl (step G) CState.init) h x := closureIter_fuel_exact wf
  rw [List.foldl_append]
  simp only [List.foldl, step, if_true, beq_self_eq_true]
  rw [mem_recordsOf, hex]

/-- The Phase-3 record emission over the popped set of a stage: for a popped `g`, each
predecessor whose lift is outside `T(h)` gives the record `(w, g)`, and each inherited record of
`g` whose source is outside `T(h)` is re-emitted. -/
@[expose] def ProgRec (G : Flow) (st : CState) (h : Nat) (lf : Nat → Nat) (popped : Nat → Prop)
    (w u : Nat) : Prop :=
  (popped u ∧ w ∈ G.verts ∧ G.plain w u = true ∧ G.anc h (lf w) = false) ∨
  (∃ g, popped g ∧ (w, u) ∈ st.ent g ∧ G.anc h w = false)

/-- **Record re-derivation at the claimed vertices (deletion side).**  The Phase-3 record
emission, run over the closure's popped representatives under an agreeing lift, writes exactly the
records of the construction's stage. -/
theorem prog_rec_exact (c : Ctx G O done h R') {lf : Nat → Nat}
    (L : LiftAgrees G (done.foldl (step G) CState.init) h lf) (w u : Nat) :
    ProgRec G (done.foldl (step G) CState.init) h lf
        (Lfp (seeds G (done.foldl (step G) CState.init) h)
          (levelEmit G (done.foldl (step G) CState.init) h lf)) w u ↔
      (w, u) ∈ ((done ++ [h]).foldl (step G) CState.init).ent h := by
  rw [ent_step_iff c]
  have rex := rebuild_exact c L
  unfold ProgRec
  constructor
  · rintro (⟨pu, wv, pl, a⟩ | ⟨g, pg, m, a⟩)
    · have r1 : G.anc h ((done.foldl (step G) CState.init).rho w) = false := by
        cases hb : G.anc h ((done.foldl (step G) CState.init).rho w)
        · rfl
        · have := ((L w wv).1).mpr hb
          rw [a] at this; cases this
      exact Fact.record ((rex u).mp pu) wv pl r1
    · exact Fact.inherit ((rex g).mp pg) m a
  · intro f
    cases f with
    | record fu wv pl r1 =>
      refine Or.inl ⟨(rex _).mpr fu, wv, pl, ?_⟩
      cases hb : G.anc h (lf w)
      · rfl
      · have := ((L w wv).1).mp hb
        rw [r1] at this; cases this
    | inherit fg m a => exact Or.inr ⟨_, (rex _).mpr fg, m, a⟩

end

section
variable {G : Flow} {O done : List Nat} {h : Nat} {R' : List Nat}

/-- **Type assignment.**  Stage `h` is irreducible exactly when the Phase-3 record emission is
non-empty. -/
theorem prog_typ_irreducible (c : Ctx G O done h R') {lf : Nat → Nat}
    (L : LiftAgrees G (done.foldl (step G) CState.init) h lf) :
    ((done ++ [h]).foldl (step G) CState.init).typ h = .irreducible ↔
      ∃ w u, ProgRec G (done.foldl (step G) CState.init) h lf
        (Lfp (seeds G (done.foldl (step G) CState.init) h)
          (levelEmit G (done.foldl (step G) CState.init) h lf)) w u := by
  have entEq : ((done ++ [h]).foldl (step G) CState.init).ent h =
      recordsOf (closure G (done.foldl (step G) CState.init) h) := by
    rw [List.foldl_append]; simp [step]
  have tEq : ((done ++ [h]).foldl (step G) CState.init).typ h =
      (step G (done.foldl (step G) CState.init) h).typ h := by
    rw [List.foldl_append]; rfl
  rw [tEq, step_typ_irreducible_iff]
  constructor
  · intro ne
    obtain ⟨⟨w, u⟩, m⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨w, u, (prog_rec_exact c L w u).mpr (by rw [entEq]; exact m)⟩
  · rintro ⟨w, u, p⟩ e
    have := (prog_rec_exact c L w u).mp p
    rw [entEq, e] at this
    cases this

end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- **Deletion-side candidate coverage (same jungle, non-tree edge).**  A stage whose post-state
return set does not reach `y` has the same value before and after the deletion; so the candidate
set `{h : y ∈ LocalBody' h}` -- the stages of `y`'s post-state chain -- contains every stage whose
value differs. -/
theorem del_differs_cand (D : DelSet C C' verts O x y) {p : Nat}
    (nc : ¬ LocalBody C'.edge (C'.jungle.Anc p) p y) : ¬ Differs C C' p := by
  have ed : ∀ a b, C.edge a b ↔ insertEdge C'.edge x y a b := D.edge'
  have hj : C.jungle = C'.jungle := D.jungle
  have bodies : ∀ v, LocalBody C.edge (C.jungle.Anc p) p v ↔
      LocalBody C'.edge (C'.jungle.Anc p) p v := by
    intro v
    rw [hj]
    have : C.edge = insertEdge C'.edge x y := funext fun a => funext fun b => propext (ed a b)
    rw [this]
    exact insert_body_unchanged (Or.inr nc)
  intro df
  rcases df with ⟨v, nv⟩ | ⟨w, u, nr⟩
  · exact nv (bodies v)
  · apply nr
    unfold Records
    rw [hj]
    have e : C.edge = insertEdge C'.edge x y := funext fun a => funext fun b => propext (ed a b)
    rw [e]
    exact records_insert_unchanged nc

/-- **Candidacy climbs the post-state header chain.**  If `y` is in `u`'s post-state local body
and `p` is `u`'s immediate post-state header, `y` is in `p`'s local body too -- the candidate set
`{h : y ∈ LocalBody' h}` is closed upward along `(KK C' verts O).hdr`. -/
theorem del_all_mono (D : DelSet C C' verts O x y) {u p : Nat} (uO : u ∈ O) (pO : p ∈ O)
    (yO : y ∈ O) (hu : LocalBody C'.edge (C'.jungle.Anc u) u y)
    (hp : (KK C' verts O).hdr u = some p) :
    LocalBody C'.edge (C'.jungle.Anc p) p y := by
  have cu : Chain (KK C' verts O) y u := (D.chainK uO yO).mpr hu
  have cp : Chain (KK C' verts O) y p := cu.trans (Chain.step hp (Chain.refl p))
  exact (D.chainK pO yO).mp cp

/-- **A pre-state claimer that also claims post-state must be the actual post-state header.**
If `q0` is `u`'s pre-state header and `q0` also claims `u` post-state, and `w` is `u`'s post-state
header and `w` also claims `u` pre-state, then `q0 = w`: each is an upper bound (by the other
state's own innermost-ness) on the other's tree position, so antisymmetry forces equality. This
is the "both claims survive" half of the case split the `mixMap_final` identity needs; the other
half (a pre-state-only claimer whose hold on `u` is lost specifically via reaching `x`) is
`del_leaver`'s content and is not resolved here. -/
theorem del_hdr_eq_of_mutual_claim (D : DelSet C C' verts O x y) {u q0 w : Nat}
    (uO : u ∈ O) (q0O : q0 ∈ O) (wO : w ∈ O)
    (hq0 : (KK C verts O).hdr u = some q0) (hw : (KK C' verts O).hdr u = some w)
    (q0post : LocalBody C'.edge (C'.jungle.Anc q0) q0 u)
    (wpre : LocalBody C.edge (C.jungle.Anc w) w u) : q0 = w := by
  obtain ⟨uneW, _, innW⟩ := (hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO).2 w hw
  obtain ⟨uneQ0, _, innQ0⟩ := (hdr_innermost C verts D.edgeIn' D.parentIn' D.memO D.sort' uO).2 q0 hq0
  have ancQ0W : C'.jungle.Anc q0 w := innW q0 q0O uneQ0 q0post
  have ancWQ0 : C.jungle.Anc w q0 := innQ0 w wO uneW wpre
  rw [D.jungle] at ancWQ0
  exact ancestor_antisymm' ancQ0W ancWQ0
end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat} {All : Nat → Prop}

/-- Same jungle: no pre-state header link is ever broken, so the boundary hypothesis `hB` of the
stage exactness holds vacuously. -/
theorem del_hB (D : DelSet C C' verts O x y) :
    ∀ k p, (KK C verts O).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q := by
  intro k p hk na
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memO D.sort'
  have := (lamC.1 k p hk).1
  rw [D.jungle] at this
  exact absurd this na

theorem del_hBk (D : DelSet C C' verts O x y) :
    ∀ k p, (KK C verts O).hdr k = some p → ¬ C'.jungle.Anc p k → All k := by
  intro k p hk na
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memO D.sort'
  have := (lamC.1 k p hk).1
  rw [D.jungle] at this
  exact absurd this na

end

section
variable {C C' : NConf Nat} {verts O done R' : List Nat} {h x y : Nat}
variable (D : DelSet C C' verts O x y)

include D in
/-- **R4 stage exactness with the stages of `y`'s post-state chain as candidates.**  On a
same-jungle non-tree deletion the coverage and boundary hypotheses are discharged, leaving only
the Phase-2 run as input. -/
theorem r4_stage_del_cand
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts O) C'.jungle
      (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) l M)
    (hl : ∀ v, LocalBody C'.edge (C'.jungle.Anc v) v y → v ∈ l) (r : Nat) :
    (Lfp (seeds (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
      (levelEmit (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
        (flhP (Flow.ofConfiguration C' verts).anc
          (mixMap C C' verts O done (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) M)
          (corrOf done (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y))
          (bodyOf' C' verts done (fun p => LocalBody C'.edge (C'.jungle.Anc p) p y)) h F n)) r ↔
      Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b r)) :=
  (r4_stage_del D.p3 (del_hBk D) (All := fun p => LocalBody C'.edge (C'.jungle.Anc p) p y) c F n hn hF
    (fun p _ nc => not_bdiffers (del_differs_cand D nc)) (del_hB D) run hl r).1

end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- **Insertion-side candidate coverage (same jungle, non-adopting edge).**  A stage whose
pre-state return set does not reach `y` has the same value after the insertion. -/
theorem ins_differs_cand (S : InsSet C C' verts O x y) {p : Nat}
    (nc : ¬ LocalBody C.edge (C.jungle.Anc p) p y) : ¬ Differs C C' p := by
  have hj : C'.jungle = C.jungle := S.jungle
  have e : C'.edge = insertEdge C.edge x y := funext fun a => funext fun b => propext (S.edge' a b)
  intro df
  rcases df with ⟨v, nv⟩ | ⟨w, u, nr⟩
  · apply nv
    rw [hj, e]
    exact (insert_body_unchanged (Or.inr nc)).symm
  · apply nr
    unfold Records
    rw [hj, e]
    exact (records_insert_unchanged nc).symm
end

end LNF.Irreducible
