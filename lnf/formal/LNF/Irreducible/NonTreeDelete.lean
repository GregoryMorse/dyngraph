module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.InsertFinal

public section

/-! The whole state after a non-tree edge deletion (`irred:inline:complete_deletion`, back-cross and
back-edge branches; `irred:thm:o5o6`).

Deleting a non-tree edge `x → y` (`x` not an ancestor of `y`, same DFS jungle) changes two kinds of
stage on `y`'s pre-state header chain:

* stages that do not contain `x` keep their bodies and lose exactly the record `(x, y)`;
* stages that contain `x` (the affected set `Aff C' x y`) may lose members.

The model repairs the first kind with one record-only walk `unpropagateIrreducible(H[y], y, x)`
(`ntPre`, `nt_prepass`) and rebuilds only the second kind with Phases 2-4 of the repair, the
affected stages as candidates (`nontree_delete_exact`).  A stale vertex left by the rebuild reached
its old stage only through the deleted edge, so it lies in the lifted backward cone of `x` inside
the candidate subtree (`nt_stale_cone`), and the Phase-4 sweep seeded with `x` finds it.

The generic record and type theorems take the non-candidate records and types as hypotheses
(`del_records_exact_gen`, `del_typ_exact_gen`), and coverage only for bodies (`BDiffers`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### The repair with non-candidate records supplied -/

/-- A stage carries a record in the construction iff its dictionary is non-empty. -/
theorem ent_ne_iff (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {k : Nat} (kO : k ∈ O) :
    (KK C verts O).ent k ≠ [] ↔ ∃ e f, Records C.edge (C.jungle.Anc k) k f e := by
  constructor
  · intro ne
    obtain ⟨⟨w, u⟩, pm⟩ := List.exists_mem_of_ne_nil _ ne
    have uO : u ∈ O := (memO u).mpr
      (edgeIn w u ((ofConfiguration_edge C verts w u).mp
        (fin_ent_edge (ofConfiguration_good C verts edgeIn parentIn) memO sort pm))).2
    exact ⟨u, w, (ent_iff_records C verts edgeIn parentIn memO sort kO uO).mp pm⟩
  · rintro ⟨e, f, rk⟩
    have eO : e ∈ O := (memO e).mpr (edgeIn f e rk.2.2.1).2
    have ent := (ent_iff_records C verts edgeIn parentIn memO sort kO eO).mpr rk
    exact fun h => by rw [h] at ent; exact List.not_mem_nil ent

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- A value-unchanged stage with an unchanged self-loop has the same type in both states. -/
theorem P3Set.typ_same (D : P3Set C C' verts O Oc) {k : Nat} (kv : k ∈ verts)
    (nd : ¬ Differs C C' k) (hs : C.edge k k ↔ C'.edge k k) :
    (KK C verts Oc).typ k = (KK C' verts O).typ k := by
  have nd1 : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have nd2 : Oc.Nodup := D.sortc.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have kO : k ∈ O := (D.memO k).mpr kv
  have kOc : k ∈ Oc := (D.memOc k).mpr kv
  have e : (KK C verts Oc).ent k ≠ [] ↔ (KK C' verts O).ent k ≠ [] := by
    rw [ent_ne_iff C verts D.edgeIn' D.parentIn' D.memOc D.sortc kOc,
      ent_ne_iff C' verts D.edgeIn D.parentIn D.memO D.sort kO]
    exact ⟨fun ⟨e, f, r⟩ => ⟨e, f, (rec_same nd).mp r⟩, fun ⟨e, f, r⟩ => ⟨e, f, (rec_same nd).mpr r⟩⟩
  rw [collapse_typ_retype (Flow.ofConfiguration C verts) nd2 kOc,
    collapse_typ_retype (Flow.ofConfiguration C' verts) nd1 kO,
    retype_same D.edgeIn' D.edgeIn nd hs]
  by_cases h : (KK C verts Oc).ent k ≠ []
  · rw [if_pos h, if_pos (e.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (e.mpr h'))]

/-- **Phases 2-3 leave every record exact, non-candidates supplied.**  `del_records_exact` with
coverage for bodies only: the non-candidate dictionaries are assumed to hold the post-state records
already (for a non-tree deletion, after the record pre-pass). -/
theorem del_records_exact_gen (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (sig : Nat → Option Nat)
    (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
      SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
    (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (lfOf : List Nat → Nat → Nat → Nat)
    (hlf : ∀ done h R', O = done ++ h :: R' → ∀ f ∈ verts,
      (C'.jungle.Anc h (lfOf done h f) ↔ C'.jungle.Anc h f))
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v))
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ¬ All k → ∀ e f,
      ms0.ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e) :
    ∀ k ∈ verts, ∀ e f,
      (p3Rec C' verts All (fun done => mixMap C C' verts Oc done All sig) lfOf clOf n [] O
        (p2Drop All ms0)).ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e := by
  have nd : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  exact p3Rec_exact All _ lfOf clOf n hn O D.memO nd
    (fun done h r e ah => del_stageHyp D All sig hsig hsig0 hcov e ah _ (hlf done h r e) _
      (hcl done h r e))
    ms0 h0

/-- **Phases 2-3 leave every type exact, non-candidates supplied.**  `del_typ_exact` with coverage
for bodies only: the non-candidate records and types are assumed to be the post-state ones already.
A candidate gets its Phase-2 retype and Phase 3's marks. -/
theorem del_typ_exact_gen (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
    (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
      SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
    (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (lfOf : List Nat → Nat → Nat → Nat)
    (hlf : ∀ done h R', O = done ++ h :: R' → ∀ f ∈ verts,
      (C'.jungle.Anc h (lfOf done h f) ↔ C'.jungle.Anc h f))
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v))
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ¬ All k → ∀ e f,
      ms0.ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ¬ All k → ms0.typ k = (KK C' verts O).typ k) :
    ∀ k ∈ verts,
      (p3Rec C' verts All (fun done => mixMap C C' verts Oc done All sig) lfOf clOf n [] O
        (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))).typ k =
      (KK C' verts O).typ k := by
  classical
  have nd : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have hst := fun done h r e ah => del_stageHyp D All sig hsig hsig0 hcov (done := done) (R' := r)
    (h := h) e ah _ (hlf done h r e) _ (hcl done h r e)
  have postIrr : ∀ k ∈ verts, (∃ e f, Records C'.edge (C'.jungle.Anc k) k f e) →
      (KK C' verts O).typ k = .irreducible := fun k kv r =>
    (collapse_typ_irreducible_iff_ent _ _ k).mpr
      ((ent_ne_iff C' verts D.edgeIn D.parentIn D.memO D.sort ((D.memO k).mpr kv)).mpr r)
  have I0 : PhInv C' verts All [] (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0)) := by
    intro k kv
    refine ⟨fun c => ?_, fun a _ e f m => m.1 a⟩
    have na : ¬ All k := c.elim id (fun x => absurd x List.not_mem_nil)
    intro e f
    exact ⟨fun m => (h0 k kv na e f).mp m.2, fun r => ⟨na, (h0 k kv na e f).mpr r⟩⟩
  have T0 : TypInv verts (baseTyp C' verts All ms0)
      (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0)) := by
    intro k kv
    by_cases ak : All k
    · refine ⟨fun ⟨_, _, m⟩ => absurd ak m.1, fun _ => ?_⟩
      simp [p2Drop, p2Typ, baseTyp, ak]
    · refine ⟨fun ⟨e, f, m⟩ => ?_, fun _ => ?_⟩
      · simp only [p2Drop, p2Typ, ak, ↓reduceIte]
        rw [ht0 k kv ak]
        exact postIrr k kv ⟨e, f, (h0 k kv ak e f).mp m.2⟩
      · simp [p2Drop, p2Typ, baseTyp, ak]
  have T := p3Rec_typ All _ lfOf clOf n hn O nd hst _ I0 T0
  have E := p3Rec_exact All _ lfOf clOf n hn O D.memO nd hst
    (p2Typ (Flow.ofConfiguration C' verts) All ms0) h0
  intro k kv
  have kO : k ∈ O := (D.memO k).mpr kv
  have tk := T k kv
  by_cases r : ∃ e f, PostR C' k e f
  · obtain ⟨e, f, rk⟩ := r
    rw [tk.1 ⟨e, f, (E k kv e f).mpr rk⟩]
    exact (postIrr k kv ⟨e, f, rk⟩).symm
  · have ne : ¬ ∃ e f, (p3Rec C' verts All (fun done => mixMap C C' verts Oc done All sig) lfOf
        clOf n [] O (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))).ent k e f :=
      fun ⟨e, f, m⟩ => r ⟨e, f, (E k kv e f).mp m⟩
    rw [tk.2 ne]
    by_cases ak : All k
    · have post0 : (KK C' verts O).ent k = [] :=
        Classical.byContradiction fun h =>
          r ((ent_ne_iff C' verts D.edgeIn D.parentIn D.memO D.sort kO).mp h)
      rw [collapse_typ_retype (Flow.ofConfiguration C' verts) nd kO, post0]
      simp [baseTyp, ak]
    · simp only [baseTyp, ak, ↓reduceIte]
      exact ht0 k kv ak

end

/-- A walk reaching `t` can be cut at its first arrival at `t`. -/
theorem reach_avoid {V : Type} {E : V → V → Prop} {u t : V} (r : Reach E u t) :
    Reach (fun a b => E a b ∧ a ≠ t) u t := by
  have key : ∀ c, Reach E u c →
      Reach (fun a b => E a b ∧ a ≠ t) u c ∨ Reach (fun a b => E a b ∧ a ≠ t) u t := by
    intro c rc
    induction rc with
    | refl => exact Or.inl Reach.refl
    | @tail b c _ st ih =>
      rcases ih with l | rr
      · by_cases bt : b = t
        · exact Or.inr (by have l' := l; rwa [bt] at l')
        · exact Or.inl (Reach.tail l ⟨st, bt⟩)
      · exact Or.inr rr
  rcases key t r with l | rr
  · exact l
  · exact rr

/-- A walk from `s` can be cut after its last visit to `s`. -/
theorem reach_from_last {V : Type} {E : V → V → Prop} {s t : V} (r : Reach E s t) :
    Reach (fun a b => E a b ∧ b ≠ s) s t := by
  induction r with
  | refl => exact Reach.refl
  | @tail b c _ st ih =>
    by_cases cs : c = s
    · subst cs; exact Reach.refl
    · exact Reach.tail ih ⟨st, cs⟩

/-! ### Non-tree deletion: stages without `x` -/

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- **The affected stages are computable before the update.**  A stage is affected exactly when it
lies on `y`'s pre-state header chain and contains `x`: whether `y` itself belongs to a body does
not depend on an edge into `y`. -/
theorem DelSet.aff_iff_chain (D : DelSet C C' verts O x y) {q : Nat} (qO : q ∈ O) :
    Aff C' x y q ↔ C.jungle.Anc q x ∧ Chain (KK C verts O) y q := by
  have hj : C.jungle = C'.jungle := D.jungle
  have yO : y ∈ O := (D.memO y).mpr D.yv
  constructor
  · rintro ⟨a, lb⟩
    exact ⟨by rw [hj]; exact a, (D.chainK' qO yO).mpr (D.lb_mono lb)⟩
  · rintro ⟨a, ch⟩
    obtain ⟨py, r⟩ := (D.chainK' qO yO).mp ch
    refine ⟨by rw [← hj]; exact a, by rw [← hj]; exact py, ?_⟩
    refine reach_mono (fun u v h => ?_) (reach_from_last r)
    obtain ⟨⟨pu, pv, ed⟩, vy⟩ := h
    refine ⟨by rw [← hj]; exact pu, by rw [← hj]; exact pv, ?_⟩
    rcases (D.edge' u v).mp ed with ed' | ⟨_, b⟩
    · exact ed'
    · exact absurd b vy

/-- A stage outside the affected set keeps its body. -/
theorem DelSet.body_keep (D : DelSet C C' verts O x y) {q : Nat} (nq : ¬ Aff C' x y q) :
    ¬ BDiffers C C' q :=
  fun ⟨v, nv⟩ => nv (D.unaff_body nq v)

/-- A stage that does not contain `x` loses exactly the record `(x, y)`. -/
theorem DelSet.rec_drop (D : DelSet C C' verts O x y) (nex : ¬ C'.edge x y) {q : Nat}
    (nq : ¬ C'.jungle.Anc q x) (f e : Nat) :
    Records C'.edge (C'.jungle.Anc q) q f e ↔
      Records C.edge (C.jungle.Anc q) q f e ∧ ¬ (f = x ∧ e = y) := by
  have lb : ∀ w, LocalBody C.edge (C.jungle.Anc q) q w ↔ LocalBody C'.edge (C'.jungle.Anc q) q w :=
    D.unaff_body (fun a => nq a.1)
  have hj : C.jungle = C'.jungle := D.jungle
  constructor
  · rintro ⟨l, ne, ed, na⟩
    refine ⟨⟨(lb e).mpr l, ne, (D.edge' f e).mpr (Or.inl ed), by rw [hj]; exact na⟩, ?_⟩
    rintro ⟨rfl, rfl⟩
    exact nex ed
  · rintro ⟨⟨l, ne, ed, na⟩, nxy⟩
    refine ⟨(lb e).mp l, ne, ?_, by rw [← hj]; exact na⟩
    rcases (D.edge' f e).mp ed with h | h
    · exact h
    · exact absurd h nxy

/-- What the record-only walk does from stage `h` up `y`'s chain: at every stage not containing `x`
it removes the record `(x, y)` and leaves the type `IRREDUCIBLE` exactly when records remain
(`REDUCIBLE` otherwise); every other stage is untouched. -/
def NTSpec (K : CState) (J : NJungle Nat) (x y h : Nat) (ms0 ms ms' : MState) : Prop :=
  (∀ u, Chain K h u → ¬ J.Anc u x →
    (∀ e f, ms'.ent u e f ↔ ms0.ent u e f ∧ ¬ (e = y ∧ f = x)) ∧
    ((∃ e f, ms'.ent u e f) → ms'.typ u = .irreducible) ∧
    ((¬ ∃ e f, ms'.ent u e f) → ms'.typ u = .reducible)) ∧
  (∀ u, (¬ Chain K h u ∨ J.Anc u x) →
    ms'.typ u = ms.typ u ∧ ∀ e f, ms'.ent u e f ↔ ms.ent u e f)

/-- Loop invariant of the record-only walk `unpropagateIrreducible(h, y, x, false)` on a non-tree
deletion, from the exact pre-state dictionary. -/
theorem unprop_nt_loop (D : DelSet C C' verts O x y) (ex : C.edge x y) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (hirr : ∀ k ∈ verts, (∃ e f, ms0.ent k e f) → ms0.typ k = .irreducible) :
    ∀ (n h : Nat) (ms : MState), prk C.jungle verts h < n → Chain (KK C verts O) y h → h ≠ y →
      (∀ u, Chain (KK C verts O) h u →
        ms.typ u = ms0.typ u ∧ ∀ e f, ms.ent u e f ↔ ms0.ent u e f) →
      NTSpec (KK C verts O) C.jungle x y h ms0 ms
        (unpropagate (KK C verts O).hdr y x n (some h) ms) := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memO D.sort'
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memO D.sort'
  have yO : y ∈ O := (D.memO y).mpr D.yv
  have chO : ∀ {a b}, Chain (KK C verts O) a b → a ∈ O → b ∈ O :=
    fun ch aO => chain_mem_O (fun v q e' => (lamC.1 v q e').2.2) ch aO
  have chAnc : ∀ {a b}, Chain (KK C verts O) a b → C.jungle.Anc b a :=
    fun ch => chain_up (fun v q e' => (lamC.1 v q e').1) ch
  intro n
  induction n with
  | zero => intro h ms hlt; omega
  | succ n ih =>
    intro h ms hlt chy hne HA
    have hO : h ∈ O := chO chy yO
    have hv : h ∈ verts := (D.memO h).mp hO
    have HAh := HA h (Chain.refl h)
    -- the pre-state record `(x, y)` sits at every stage of `y`'s chain not containing `x`
    have recH : ¬ C.jungle.Anc h x → ms.ent h y x := fun nx =>
      (HAh.2 y x).mpr ((h0 h hv y x).mpr
        ⟨(D.chainK' hO yO).mp chy, fun q => hne q.symm, ex, nx⟩)
    have noRecX : C.jungle.Anc h x → ¬ ms.ent h y x := fun ax m =>
      ((h0 h hv y x).mp ((HAh.2 y x).mp m)).2.2.2 ax
    by_cases hent : ∃ e f, ms.ent h e f
    · have step_eq : unpropagate (KK C verts O).hdr y x (n + 1) (some h) ms =
          unpropagate (KK C verts O).hdr y x n ((KK C verts O).hdr h)
            (demoteIfEmpty (dropRec ms h y x) h) := by
        simp [unpropagate, hent]
      rw [step_eq]
      obtain ⟨ms2, hms2⟩ : ∃ m, m = demoteIfEmpty (dropRec ms h y x) h := ⟨_, rfl⟩
      rw [← hms2]
      have ms2ent : ∀ u e f, ms2.ent u e f ↔ ms.ent u e f ∧ ¬ (u = h ∧ e = y ∧ f = x) := by
        intro u e f; rw [hms2, demote_ent]; exact Iff.rfl
      have ms2typNe : ∀ u, u ≠ h → ms2.typ u = ms.typ u := fun u hu => by
        rw [hms2, demote_typ_ne _ hu]; rfl
      have hs1 : (∃ e f, (dropRec ms h y x).ent h e f) ↔ ∃ e f, ms2.ent h e f := by
        rw [hms2, demote_ent]
      have msTyp : ms.typ h = .irreducible := by
        rw [HAh.1]
        obtain ⟨e, f, r⟩ := hent
        exact hirr h hv ⟨e, f, (HAh.2 e f).mp r⟩
      -- the walk at `h`
      have atH : (¬ C.jungle.Anc h x →
          (∀ e f, ms2.ent h e f ↔ ms0.ent h e f ∧ ¬ (e = y ∧ f = x)) ∧
          ((∃ e f, ms2.ent h e f) → ms2.typ h = .irreducible) ∧
          ((¬ ∃ e f, ms2.ent h e f) → ms2.typ h = .reducible)) ∧
        (C.jungle.Anc h x → ms2.typ h = ms.typ h ∧ ∀ e f, ms2.ent h e f ↔ ms.ent h e f) := by
        refine ⟨fun _ => ⟨fun e f => ?_, fun hs => ?_, fun hs => ?_⟩, fun ax => ⟨?_, fun e f => ?_⟩⟩
        · rw [ms2ent, HAh.2 e f]
          exact ⟨fun ⟨r, q⟩ => ⟨r, fun ⟨a, b⟩ => q ⟨rfl, a, b⟩⟩,
            fun ⟨r, q⟩ => ⟨r, fun ⟨_, a, b⟩ => q ⟨a, b⟩⟩⟩
        · rw [hms2, demote_typ_has _ (hs1.mpr hs)]; exact msTyp
        · rw [hms2]; exact demote_typ_none _ (fun q => hs (hs1.mp q)) msTyp
        · have has : ∃ e f, (dropRec ms h y x).ent h e f := by
            obtain ⟨e, f, r⟩ := hent
            refine ⟨e, f, r, fun ⟨_, a, b⟩ => ?_⟩
            subst a; subst b
            exact noRecX ax r
          rw [hms2, demote_typ_has _ has]; rfl
        · rw [ms2ent]
          refine ⟨fun r => r.1, fun r => ⟨r, fun ⟨_, a, b⟩ => ?_⟩⟩
          subst a; subst b
          exact noRecX ax r
      cases hh : (KK C verts O).hdr h with
      | none =>
        have above : ∀ u, Chain (KK C verts O) h u → u = h := by
          intro u cu
          cases cu with
          | refl _ => rfl
          | step e _ => rw [hh] at e; cases e
        have eqr : unpropagate (KK C verts O).hdr y x n none ms2 = ms2 := by
          cases n <;> simp [unpropagate]
        rw [eqr]
        refine ⟨fun u hu nx => ?_, fun u hu => ?_⟩
        · rw [above u hu] at nx ⊢; exact atH.1 nx
        · by_cases uh : u = h
          · rw [uh] at hu ⊢
            rcases hu with nc | ax
            · exact absurd (Chain.refl h) nc
            · exact atH.2 ax
          · exact ⟨ms2typNe u uh, fun e f => by
              rw [ms2ent]; exact ⟨fun r => r.1, fun r => ⟨r, fun ⟨q, _⟩ => uh q⟩⟩⟩
      | some p =>
        have lp := lamC.1 h p hh
        have chp : Chain (KK C verts O) h p := Chain.step hh (Chain.refl p)
        have chyp : Chain (KK C verts O) y p := Chain.trans chy chp
        have plt : C.jungle.pre (some p) < C.jungle.pre (some h) := proper_ancestor_pre_lt' lp.1 lp.2.1
        have rkp : prk C.jungle verts p < prk C.jungle verts h :=
          prk_lt C.jungle verts ((D.memO p).mp lp.2.2) plt
        have prey : C.jungle.pre (some h) < C.jungle.pre (some y) :=
          proper_ancestor_pre_lt' (chAnc chy) hne
        have py : p ≠ y := fun q => by rw [q] at plt; omega
        have notback : ¬ Chain (KK C verts O) p h := fun c => lp.2.1 (chain_antisymm acyc chp c).symm
        have HA2 : ∀ u, Chain (KK C verts O) p u →
            ms2.typ u = ms0.typ u ∧ ∀ e f, ms2.ent u e f ↔ ms0.ent u e f := by
          intro u cu
          have uh : u ≠ h := fun q => by rw [q] at cu; exact notback cu
          have hu := HA u (Chain.trans chp cu)
          refine ⟨by rw [ms2typNe u uh]; exact hu.1, fun e f => ?_⟩
          rw [ms2ent]
          exact ⟨fun r => (hu.2 e f).mp r.1, fun r => ⟨(hu.2 e f).mpr r, fun ⟨q, _⟩ => uh q⟩⟩
        obtain ⟨R1, R2⟩ := ih p ms2 (by omega) chyp py HA2
        refine ⟨fun u hu nx => ?_, fun u hu => ?_⟩
        · by_cases uh : u = h
          · rw [uh] at nx ⊢
            obtain ⟨t, en⟩ := R2 h (Or.inl notback)
            obtain ⟨a1, a2, a3⟩ := atH.1 nx
            refine ⟨fun e f => (en e f).trans (a1 e f), fun hs => ?_, fun hs => ?_⟩
            · rw [t]; obtain ⟨e, f, r⟩ := hs; exact a2 ⟨e, f, (en e f).mp r⟩
            · rw [t]; exact a3 (fun ⟨e, f, r⟩ => hs ⟨e, f, (en e f).mpr r⟩)
          · have cu : Chain (KK C verts O) p u := by
              cases hu with
              | refl _ => exact absurd rfl uh
              | step e r => rw [hh] at e; cases e; exact r
            exact R1 u cu nx
        · by_cases uh : u = h
          · rw [uh] at hu ⊢
            obtain ⟨t, en⟩ := R2 h (Or.inl notback)
            rcases hu with nc | ax
            · exact absurd (Chain.refl h) nc
            · obtain ⟨t2, en2⟩ := atH.2 ax
              exact ⟨t.trans t2, fun e f => (en e f).trans (en2 e f)⟩
          · have R2u : ¬ Chain (KK C verts O) p u ∨ C.jungle.Anc u x := by
              rcases hu with nc | ax
              · exact Or.inl fun c => nc (Chain.trans chp c)
              · exact Or.inr ax
            obtain ⟨t, en⟩ := R2 u R2u
            refine ⟨by rw [t]; exact ms2typNe u uh, fun e f => ?_⟩
            rw [en e f, ms2ent]
            exact ⟨fun r => r.1, fun r => ⟨r, fun ⟨q, _⟩ => uh q⟩⟩
    · -- no records at `h`: the walk stops, and `x ∈ T(h)` already
      have step_eq : unpropagate (KK C verts O).hdr y x (n + 1) (some h) ms = ms := by
        simp [unpropagate, hent]
      rw [step_eq]
      refine ⟨fun u hu nx => ?_, fun u _ => ⟨rfl, fun _ _ => Iff.rfl⟩⟩
      exfalso
      have nhx : ¬ C.jungle.Anc h x := fun ax => nx (ancestor_trans' (chAnc hu) ax)
      exact hent ⟨y, x, recH nhx⟩

/-- The record pre-pass of a non-tree deletion: one record-only walk
`unpropagateIrreducible(H[y], y, x, false)` up `y`'s pre-state chain. -/
noncomputable abbrev ntPre (C : NConf Nat) (verts O : List Nat) (x y n : Nat) (ms0 : MState) :
    MState :=
  unpropagate (KK C verts O).hdr y x n ((KK C verts O).hdr y) ms0

/-- **The record pre-pass is exact outside the affected set.**  After one record-only walk from
`H[y]`, every stage that does not both contain `x` and hold `y` carries its post-state records and
type: a stage of `y`'s chain below the first one containing `x` has lost the record `(x, y)` (and is
demoted to `REDUCIBLE` if that was its last record); every other such stage is value-unchanged. -/
theorem nt_prepass (D : DelSet C C' verts O x y) (nex : ¬ C'.edge x y) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts O).typ k) (n : Nat)
    (hn : prk C.jungle verts y ≤ n) :
    ∀ k ∈ verts, ¬ Aff C' x y k →
      (∀ e f, (ntPre C verts O x y n ms0).ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e) ∧
      (ntPre C verts O x y n ms0).typ k = (KK C' verts O).typ k := by
  classical
  have P := D.p3
  have ex : C.edge x y := (D.edge' x y).mpr (Or.inr ⟨rfl, rfl⟩)
  have hj : C.jungle = C'.jungle := D.jungle
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memO D.sort'
  have yO : y ∈ O := (D.memO y).mpr D.yv
  have nd1 : O.Nodup := P.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have xy : x ≠ y := fun e => D.notAnc (by rw [e]; exact ancestor_refl' C'.jungle y)
  have hself : ∀ k, C.edge k k ↔ C'.edge k k := by
    intro k
    constructor
    · intro h
      rcases (D.edge' k k).mp h with h | ⟨a, b⟩
      · exact h
      · exact absurd (a.symm.trans b) xy
    · intro h; exact (D.edge' k k).mpr (Or.inl h)
  have hirr : ∀ k ∈ verts, (∃ e f, ms0.ent k e f) → ms0.typ k = .irreducible := by
    intro k kv ⟨e, f, m⟩
    rw [ht0 k kv]
    exact (collapse_typ_irreducible_iff_ent _ _ k).mpr
      ((ent_ne_iff C verts D.edgeIn' D.parentIn' D.memO D.sort' ((D.memO k).mpr kv)).mpr
        ⟨e, f, (h0 k kv e f).mp m⟩)
  -- a stage outside the affected set whose body does not hold `y` below a stage without `x`
  -- is value-unchanged
  have ndOut : ∀ k ∈ verts, ¬ Aff C' x y k →
      (k ≠ y → LocalBody C.edge (C.jungle.Anc k) k y → ¬ C.jungle.Anc k x → False) →
      ¬ Differs C C' k := by
    intro k kv na cond
    by_cases lb : LocalBody C'.edge (C'.jungle.Anc k) k y
    · have nx : ¬ C'.jungle.Anc k x := fun a => na ⟨a, lb⟩
      by_cases ky : k = y
      · rw [ky] at nx ⊢
        rintro (⟨v, nv⟩ | ⟨f, e, nr'⟩)
        · exact nv (D.unaff_body (fun a => nx a.1) v)
        · exact nr' ((D.rec_drop nex nx f e).trans
            ⟨fun ⟨r, _⟩ => r, fun r => ⟨r, fun ⟨_, b⟩ => r.2.1 b⟩⟩).symm
      · exact (cond ky (D.lb_mono lb) (by rw [hj]; exact nx)).elim
    · exact del_differs_cand D lb
  have unchanged : ∀ k ∈ verts, ¬ Differs C C' k →
      (∀ e f, ms0.ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e) ∧
      ms0.typ k = (KK C' verts O).typ k :=
    fun k kv nd => ⟨fun e f => (h0 k kv e f).trans (rec_same nd),
      (ht0 k kv).trans (P.typ_same kv nd (hself k))⟩
  intro k kv na
  have kO : k ∈ O := (D.memO k).mpr kv
  cases hy : (KK C verts O).hdr y with
  | none =>
    have eq : ntPre C verts O x y n ms0 = ms0 := by
      show unpropagate (KK C verts O).hdr y x n ((KK C verts O).hdr y) ms0 = ms0
      rw [hy]; cases n <;> simp [unpropagate]
    rw [eq]
    refine unchanged k kv (ndOut k kv na fun ky lb _ => ?_)
    cases (D.chainK' kO yO).mpr lb with
    | refl _ => exact ky rfl
    | step e _ => rw [hy] at e; cases e
  | some p =>
    have lp := lamC.1 y p hy
    have chyp : Chain (KK C verts O) y p := Chain.step hy (Chain.refl p)
    have plt : prk C.jungle verts p < n :=
      Nat.lt_of_lt_of_le (prk_lt C.jungle verts ((D.memO p).mp lp.2.2)
        (proper_ancestor_pre_lt' lp.1 lp.2.1)) hn
    obtain ⟨R1, R2⟩ := unprop_nt_loop D ex ms0 h0 hirr n p ms0 plt chyp lp.2.1
      (fun _ _ => ⟨rfl, fun _ _ => Iff.rfl⟩)
    have eq : ntPre C verts O x y n ms0 = unpropagate (KK C verts O).hdr y x n (some p) ms0 := by
      show unpropagate (KK C verts O).hdr y x n ((KK C verts O).hdr y) ms0 = _
      rw [hy]
    rw [eq]
    by_cases inR : Chain (KK C verts O) p k ∧ ¬ C.jungle.Anc k x
    · obtain ⟨a1, a2, a3⟩ := R1 k inR.1 inR.2
      have nx' : ¬ C'.jungle.Anc k x := by rw [← hj]; exact inR.2
      have entK : ∀ e f, (unpropagate (KK C verts O).hdr y x n (some p) ms0).ent k e f ↔
          Records C'.edge (C'.jungle.Anc k) k f e := by
        intro e f
        rw [a1 e f, h0 k kv e f, D.rec_drop nex nx' f e]
        exact ⟨fun ⟨r, q⟩ => ⟨r, fun ⟨a, b⟩ => q ⟨b, a⟩⟩, fun ⟨r, q⟩ => ⟨r, fun ⟨a, b⟩ => q ⟨b, a⟩⟩⟩
      refine ⟨entK, ?_⟩
      by_cases hs : ∃ e f, (unpropagate (KK C verts O).hdr y x n (some p) ms0).ent k e f
      · rw [a2 hs]
        obtain ⟨e, f, r⟩ := hs
        exact ((collapse_typ_irreducible_iff_ent _ _ k).mpr
          ((ent_ne_iff C' verts P.edgeIn P.parentIn P.memO P.sort kO).mpr
            ⟨e, f, (entK e f).mp r⟩)).symm
      · rw [a3 hs]
        -- no record left; the body still holds `y`, so the post-state type is `REDUCIBLE`
        have post0 : (KK C' verts O).ent k = [] :=
          Classical.byContradiction fun h => by
            obtain ⟨e, f, r⟩ := (ent_ne_iff C' verts P.edgeIn P.parentIn P.memO P.sort kO).mp h
            exact hs ⟨e, f, (entK e f).mpr r⟩
        have chyk : Chain (KK C verts O) y k := Chain.trans chyp inR.1
        have ky : k ≠ y := by
          intro q
          rw [q] at chyk
          exact lp.2.1 (chain_antisymm (collapse_acyclic C verts D.edgeIn' D.parentIn' D.memO
            D.sort') chyp (by rw [q] at inR; exact inR.1)).symm
        have lbk : LocalBody C'.edge (C'.jungle.Anc k) k y :=
          (D.unaff_body (fun a => nx' a.1) y).mp ((D.chainK' kO yO).mp chyk)
        rw [collapse_typ_retype (Flow.ofConfiguration C' verts) nd1 kO, post0]
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        unfold retype
        rw [if_neg ((wl_ne_iff C' verts P.edgeIn k).mpr ⟨y, fun q => ky q.symm, lbk⟩)]
    · have fr := R2 k (by
        by_cases c : Chain (KK C verts O) p k
        · exact Or.inr (Classical.byContradiction fun nx => inR ⟨c, nx⟩)
        · exact Or.inl c)
      have nd := ndOut k kv na fun ky lb nx => by
        cases (D.chainK' kO yO).mpr lb with
        | refl _ => exact ky rfl
        | step e rest => rw [hy] at e; cases e; exact inR ⟨rest, nx⟩
      obtain ⟨u1, u2⟩ := unchanged k kv nd
      exact ⟨fun e f => (fr.2 e f).trans (u1 e f), fr.1.trans u2⟩

/-! ### Non-tree deletion: the stale vertices -/

/-- **Stale vertices of a non-tree deletion lie in the cone of `x`.**  A vertex that no rebuilt stage
claims, whose entry is a rebuilt (affected) stage `c0`, reached `c0` before the deletion only
through the deleted edge: it lies in the lifted backward cone of `x` under any push guard that
admits the proper descendants of the affected stages. -/
theorem nt_stale_cone (D : DelSet C C' verts O x y) (sig : Nat → Option Nat)
    (hsig : ∀ u h1 lam, Aff C' x y u → (KK C verts O).hdr u = some h1 → NcaO C'.jungle lam u h1 →
      SigmaIs (KK C verts O) C'.jungle (Aff C' x y) lam h1 (sig u))
    (hsig0 : ∀ u, (KK C verts O).hdr u = none → sig u = none)
    (ok : Nat → Prop) (hok : ∀ c w, Aff C' x y c → C'.jungle.Anc c w → w ≠ c → ok w)
    {u c0 : Nat} (uv : u ∈ verts)
    (bf : bodyOf' C' verts O (Aff C' x y) u = false)
    (e : mixMap C C' verts O O (Aff C' x y) sig u = some c0)
    (cc : corrOf O (Aff C' x y) c0 = true) :
    ConeG C' ok (fun s => s = x) u := by
  classical
  have P := D.p3
  have hj : C.jungle = C'.jungle := D.jungle
  have lamC' := laminarity C' verts P.edgeIn P.parentIn P.memO P.sort
  have cc' : c0 ∈ O ∧ Aff C' x y c0 := by unfold corrOf at cc; simpa using cc
  have au : ¬ Aff C' x y u := by
    intro au
    have corrU : corrOf O (Aff C' x y) u = true := by unfold corrOf; simp [(D.memO u).mpr uv, au]
    exact mix_hsigma P (Aff C' x y) sig hsig hsig0 (done := O) corrU bf e cc'.2
  have mb := mix_base (C := C) (Oc := O) (sig := sig) bf
  unfold baseMap at mb
  simp only [au, ↓reduceIte] at mb
  have e1 : (KK C verts O).hdr u = some c0 := by rw [← mb]; exact e
  have uO : u ∈ O := (D.memO u).mpr uv
  obtain ⟨uc0, lbpre, innerPre⟩ :=
    (hdr_innermost C verts D.edgeIn' D.parentIn' D.memO D.sort' uO).2 c0 e1
  have innPost := hdr_innermost C' verts P.edgeIn P.parentIn P.memO P.sort uO
  have c0u' : C'.jungle.Anc c0 u := by rw [← hj]; exact lbpre.1
  -- no stage of `T(c0)` above `u` holds `u` after the deletion
  have star : ∀ b, C'.jungle.Anc c0 b → C'.jungle.Anc b u → b ≠ u →
      ¬ LocalBody C'.edge (C'.jungle.Anc b) b u := by
    intro b c0b bu' bu lbb
    have bO : b ∈ O := (D.memO b).mpr (anc_mem_of_target P.parentIn bu' uv)
    cases hd : (KK C' verts O).hdr u with
    | none => exact (innPost.1.mp hd) b bO ⟨fun q => bu q.symm, lbb⟩
    | some p =>
      obtain ⟨_, lbp', inner⟩ := innPost.2 p hd
      have bp : C'.jungle.Anc b p := inner b bO (fun q => bu q.symm) lbb
      have pO : p ∈ O := (lamC'.1 u p hd).2.2
      have np : ¬ Aff C' x y p := fun ap => by
        have : bodyOf' C' verts O (Aff C' x y) u = true := bodyOf'_true.mpr ⟨p, hd, ap⟩
        rw [bf] at this; cases this
      have lbp : LocalBody C.edge (C.jungle.Anc p) p u := (D.unaff_body np u).mpr lbp'
      have pu : p ≠ u := (lamC'.1 u p hd).2.1
      have pc0 : C.jungle.Anc p c0 := innerPre p pO (fun q => pu q.symm) lbp
      have c0p : C.jungle.Anc c0 p := by rw [hj]; exact ancestor_trans' c0b bp
      rw [← ancestor_antisymm' c0p pc0] at np
      exact np cc'.2
  have nlb0 : ¬ LocalBody C'.edge (C'.jungle.Anc c0) c0 u :=
    star c0 (ancestor_refl' C'.jungle c0) c0u' (fun q => uc0 q.symm)
  -- the pre-state membership walk of `u` used the deleted edge: its prefix reaches `x`
  have walk : Reach (fun a b => C'.edge a b ∧ C'.jungle.Anc c0 a ∧ a ≠ c0) u x := by
    have key : ∀ b, Reach (fun a b => inside C.edge (C.jungle.Anc c0) a b ∧ a ≠ c0) u b →
        Reach (fun a b => inside C'.edge (C'.jungle.Anc c0) a b ∧ a ≠ c0) u b ∨
        Reach (fun a b => C'.edge a b ∧ C'.jungle.Anc c0 a ∧ a ≠ c0) u x := by
      intro b r
      induction r with
      | refl => exact Or.inl Reach.refl
      | @tail b' b'' _ st ih =>
        rcases ih with l | rr
        · obtain ⟨⟨pa, pb, ed⟩, ne⟩ := st
          rcases (D.edge' b' b'').mp ed with ed' | ⟨a1, _⟩
          · exact Or.inl (Reach.tail l ⟨⟨by rw [← hj]; exact pa, by rw [← hj]; exact pb, ed'⟩, ne⟩)
          · rw [a1] at l
            exact Or.inr (reach_mono (fun a b h => ⟨h.1.2.2, h.1.1, h.2⟩) l)
        · exact Or.inr rr
    rcases key c0 (reach_avoid lbpre.2) with l | rr
    · exact absurd ⟨c0u', reach_mono (fun a b h => h.1) l⟩ nlb0
    · exact rr
  exact cone_complete_g C' ok (fun s => s = x) c0 (fun w a ne _ => hok c0 w cc'.2 a ne) rfl
    (Or.inl cc'.2.1) c0u' uc0 star walk

/-! ### Non-tree deletion: the whole state -/

/-- The state left by the record pre-pass and Phases 2-3 of a non-tree deletion, the affected
stages as candidates. -/
noncomputable abbrev ntState (C C' : NConf Nat) (verts O : List Nat) (x y : Nat)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F nu : Nat) (ms0 : MState) :
    MState :=
  delState C C' verts O O (Aff C' x y) M clOf n F (ntPre C verts O x y nu ms0)

/-- The vertices visited by the Phase-4 sweep of a non-tree deletion: seeded with `x`, pushing raw
non-back predecessors and record sources that are proper descendants of `H`. -/
noncomputable abbrev ntVisited (C' : NConf Nat) (verts : List Nat) (H : Nat) (ms : MState)
    (fuel : Nat) (wl0 : List Nat) : List Nat :=
  (coneSweep (sweepNb C' verts ms) (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel (wl0, [])).2

/-- **Non-tree edge deletion repairs the whole state.**  Deleting a non-tree edge `x → y` (back or
cross; same DFS jungle): run one record-only walk up `y`'s chain, then Phases 2-3 with the affected
stages (those containing `x` whose body holds `y`) as candidates, then the Phase-4 sweep seeded with
`x`, pushing only proper descendants of a common ancestor `H` of the affected stages.  Starting from
the exact pre-state (records and types),

1. every record dictionary is the post-state record set,
2. every loop type is the post-state type,
3. the Phase-4 sweep terminates within its fuel, and
4. every header is the post-state header. -/
theorem nontree_delete_exact (D : DelSet C C' verts O x y) (nex : ¬ C'.edge x y)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts O) C'.jungle (Aff C' x y) l M)
    (hl : ∀ v, Aff C' x y v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ p3Popped C C' verts O done (Aff C' x y) M h F F v)
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts O).typ k)
    (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (H : Nat) (hH : ∀ c, Aff C' x y c → C'.jungle.Anc H c)
    (wl0 : List Nat) (hx : x ∈ wl0) (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    (∀ k ∈ verts, ∀ e f, (ntState C C' verts O x y M clOf n F nu ms0).ent k e f ↔
      Records C'.edge (C'.jungle.Anc k) k f e) ∧
    (∀ k ∈ verts, (ntState C C' verts O x y M clOf n F nu ms0).typ k = (KK C' verts O).typ k) ∧
    (coneSweep (sweepNb C' verts (ntState C C' verts O x y M clOf n F nu ms0))
      (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel (wl0, [])).1 = [] ∧
    (∀ u ∈ verts, regSweep C C' verts O O (Aff C' x y) M (fun _ => True) F
      (ntVisited C' verts H (ntState C C' verts O x y M clOf n F nu ms0) fuel wl0) u =
      (KK C' verts O).hdr u) := by
  classical
  have P := D.p3
  have hcovB : ∀ p ∈ O, ¬ Aff C' x y p → ¬ BDiffers C C' p := fun p _ np => D.body_keep np
  obtain ⟨hsig, hsig0, hlf⟩ := delRun_hyps P _ (del_hBk D) hcovB (del_hB D) run hl F hF
  have hcl' : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v) := by
    intro done h R' eq v
    have c : Ctx (Flow.ofConfiguration C' verts) O done h R' :=
      ⟨ofConfiguration_good C' verts P.edgeIn P.parentIn, P.memO, eq, P.sort⟩
    have S := r4_stage_full P (Aff C' x y) (del_hBk D) c F F hF (Nat.le_refl F) hcovB (del_hB D)
      run hl
    exact (hcl done h R' eq v).trans (and_congr_right fun _ => S.1 v)
  have pp := nt_prepass D nex ms0 h0 ht0 nu hnu
  have ex := del_records_exact_gen P _ M hsig hsig0 hcovB
    (fun done h => p3Lift C C' verts O done (Aff C' x y) M h F F) hlf clOf hcl' n hn
    (p2Typ (Flow.ofConfiguration C' verts) (Aff C' x y) (ntPre C verts O x y nu ms0))
    (fun k kv nk e f => (pp k kv nk).1 e f)
  have ty := del_typ_exact_gen P _ M hsig hsig0 hcovB _ hlf clOf hcl' n hn
    (ntPre C verts O x y nu ms0) (fun k kv nk e f => (pp k kv nk).1 e f)
    (fun k kv nk => (pp k kv nk).2)
  have fin := sweepNb_done C' verts (ntState C C' verts O x y M clOf n F nu ms0)
    (fun w => C'.jungle.Anc H w ∧ w ≠ H) wl0 hwl fuel hfuel
  refine ⟨ex, ty, fin, fun u uv => ?_⟩
  have ceq : corrOf O (fun p => Aff C' x y p ∧ True) = corrOf O (Aff C' x y) := by
    funext p; unfold corrOf; simp
  refine final_hdr P _ M hsig hsig0 hcovB (del_hB D) F _ uv ?_
  refine reg_phase4 P _ M hsig hsig0 (del_hBk D) hcovB (del_hB D) F hF (fun _ => True)
    (fun _ => False) (fun _ _ _ _ nR => absurd trivial nR) _ uv (fun bf c0 e cc => ?_)
  rw [ceq] at cc
  have cone := nt_stale_cone D M hsig hsig0 (fun w => C'.jungle.Anc H w ∧ w ≠ H)
    (fun c w ac cw ne => ⟨ancestor_trans' (hH c ac) cw, fun q => ne (by
      rw [q] at cw ⊢; exact ancestor_antisymm' (hH c ac) cw)⟩) uv bf e cc
  exact coneSweep_covers_g C' _ (fun s => s = x) _ (fun a b ed na => sweepNb_raw _ P.edgeIn ed na)
    (fun b f e r => sweepNb_rec P.edgeIn ex r) wl0 (fun s hs => by rw [hs]; exact hx) fuel fin u
    cone

end

end LNF.Irreducible
