module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.NonTreeDelete
public import LNF.Irreducible.ClaimAction
import LNF.Irreducible.PrefixFacts

public section

/-! Records and types after a non-adopting back or cross edge insertion (`irred:thm:o2o3`,
`irred:alg:inc-driver`, back and cross branches; the records side of `dispatch_headers_real`).

Inserting `x → y` (`x` not an ancestor of `y`, same DFS jungle) changes two kinds of stage on `y`'s
header chain:

* stages that do not contain `x` keep their bodies and gain exactly the record `(x, y)`;
* stages that contain `x` (the affected set `Aff C x y`) may gain members, and with them the outside
  in-edges of the new members.

The driver first walks `propagateIrreducible(H[y], y, x)` up the chain (`insPre`, `ins_prepass`);
the walk stops at the first stage containing `x`.  The dispatch then climbs the affected stages; at
each it marks the stage a header and claims its new level members, calling
`propagateIrreducible(head, e, f)` for the groups `loopPredsActual` returns outside `T(head)`.

The claims are modelled by any claim list per stage whose members are post-state level members of the
stage and which contains every new level member and every affected one (`hcl1`, `hcl2`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- The same-jungle insertion is the case `Oc = O` of the two-state setting. -/
theorem InsSet.p3 (S : InsSet C C' verts O x y) : P3Set C C' verts O O :=
  ⟨S.edgeIn', S.parentIn', S.edgeIn, S.parentIn, S.memO, S.memO, S.sort', S.sort⟩

/-- **The affected stages are computable before the update**: the stages of `y`'s pre-state header
chain that contain `x`. -/
theorem InsSet.aff_iff_chain (S : InsSet C C' verts O x y) {q : Nat} (qO : q ∈ O) :
    Aff C x y q ↔ C.jungle.Anc q x ∧ Chain (KK C verts O) y q := by
  unfold Aff
  exact and_congr_right fun _ => (S.chainK qO ((S.memO y).mpr S.yv)).symm

/-- A stage that does not contain `x` gains exactly the record `(x, y)`, when its body holds `y`. -/
theorem InsSet.rec_add (S : InsSet C C' verts O x y) {q : Nat} (nq : ¬ C.jungle.Anc q x)
    (f e : Nat) :
    Records C'.edge (C'.jungle.Anc q) q f e ↔
      Records C.edge (C.jungle.Anc q) q f e ∨
        (f = x ∧ e = y ∧ LocalBody C.edge (C.jungle.Anc q) q y ∧ y ≠ q) := by
  have lb : ∀ w, LocalBody C'.edge (C'.jungle.Anc q) q w ↔ LocalBody C.edge (C.jungle.Anc q) q w :=
    S.unaff_body (fun a => nq a.1)
  have hj : C'.jungle = C.jungle := S.jungle
  constructor
  · rintro ⟨l, ne, ed, na⟩
    rcases (S.edge' f e).mp ed with ed' | ⟨a, b⟩
    · exact Or.inl ⟨(lb e).mp l, ne, ed', by rw [← hj]; exact na⟩
    · refine Or.inr ⟨a, b, ?_, ?_⟩
      · rw [← b]; exact (lb e).mp l
      · rw [← b]; exact ne
  · rintro (⟨l, ne, ed, na⟩ | ⟨a, b, l, ne⟩)
    · exact ⟨(lb e).mpr l, ne, (S.edge' f e).mpr (Or.inl ed), by rw [hj]; exact na⟩
    · refine ⟨(lb e).mpr (by rw [b]; exact l), by rw [b]; exact ne,
        (S.edge' f e).mpr (Or.inr ⟨a, b⟩), ?_⟩
      rw [hj, a]; exact nq

/-- What the walk `propagateIrreducible(h, y, x)` does on a back or cross insertion: at every stage of
the chain from `h` that does not contain `x` it adds the record `(x, y)` and marks the stage
`IRREDUCIBLE`; every other stage is untouched. -/
def PTSpec (K : CState) (J : NJungle Nat) (x y h : Nat) (ms0 ms ms' : MState) : Prop :=
  (∀ u, Chain K h u → ¬ J.Anc u x →
    (∀ e f, ms'.ent u e f ↔ ms0.ent u e f ∨ (e = y ∧ f = x)) ∧ ms'.typ u = .irreducible) ∧
  (∀ u, (¬ Chain K h u ∨ J.Anc u x) →
    ms'.typ u = ms.typ u ∧ ∀ e f, ms'.ent u e f ↔ ms.ent u e f)

/-- Loop invariant of the walk `propagateIrreducible(h, y, x)` on a back or cross insertion, from
the exact pre-state dictionary. -/
theorem prop_nt_loop (S : InsSet C C' verts O x y) (nex : ¬ C.edge x y)
    (anc : Nat → Nat → Bool) (hanc : ∀ a b, anc a b = true ↔ C.jungle.Anc a b) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e) :
    ∀ (n h : Nat) (ms : MState), prk C.jungle verts h < n → Chain (KK C verts O) y h → h ≠ y →
      (∀ u, Chain (KK C verts O) h u →
        ms.typ u = ms0.typ u ∧ ∀ e f, ms.ent u e f ↔ ms0.ent u e f) →
      (∀ e f, ms.ent y e f ↔ ms0.ent y e f) →
      PTSpec (KK C verts O) C.jungle x y h ms0 ms
        (propagate anc (KK C verts O).hdr y x n (some h) ms).2 := by
  classical
  have lamC := laminarity C verts S.edgeIn S.parentIn S.memO S.sort
  have acyc := collapse_acyclic C verts S.edgeIn S.parentIn S.memO S.sort
  have yO : y ∈ O := (S.memO y).mpr S.yv
  have chO : ∀ {a b}, Chain (KK C verts O) a b → a ∈ O → b ∈ O :=
    fun ch aO => chain_mem_O (fun v q e' => (lamC.1 v q e').2.2) ch aO
  have chAnc : ∀ {a b}, Chain (KK C verts O) a b → C.jungle.Anc b a :=
    fun ch => chain_up (fun v q e' => (lamC.1 v q e').1) ch
  intro n
  induction n with
  | zero => intro h ms hlt; omega
  | succ n ih =>
    intro h ms hlt chy hne HA HB
    have hO : h ∈ O := chO chy yO
    have hv : h ∈ verts := (S.memO h).mp hO
    by_cases hx : anc h x = true
    · have ax : C.jungle.Anc h x := (hanc h x).mp hx
      have eq : propagate anc (KK C verts O).hdr y x (n + 1) (some h) ms = (some h, ms) := by
        simp [propagate, hx]
      rw [eq]
      exact ⟨fun u hu nx => absurd (ancestor_trans' (chAnc hu) ax) nx,
        fun u _ => ⟨rfl, fun _ _ => Iff.rfl⟩⟩
    · have nx : ¬ C.jungle.Anc h x := fun a => hx ((hanc h x).mpr a)
      have hxf : anc h x = false := by simpa using hx
      have he : ¬ ms.ent h y x := fun m =>
        nex ((h0 h hv y x).mp (((HA h (Chain.refl h)).2 y x).mp m)).2.2.1
      have step_eq : propagate anc (KK C verts O).hdr y x (n + 1) (some h) ms =
          propagate anc (KK C verts O).hdr y x n ((KK C verts O).hdr h)
            (addRecs anc ms (markIrr ms h) h y x) := by
        simp [propagate, hxf, he]
      rw [step_eq]
      -- inherited copies are already present (the body of `h` contains that of `y`)
      have inherit : ∀ e f, ms.ent y e f → anc h f = false → ms.ent h e f := by
        intro e f hy hf
        obtain ⟨lb, une, ed, _⟩ := (h0 y S.yv e f).mp ((HB e f).mp hy)
        have eO : e ∈ O := (S.memO e).mpr (S.edgeIn f e ed).2
        have ce : Chain (KK C verts O) e y := (S.chainK yO eO).mpr lb
        have ceh : Chain (KK C verts O) e h := Chain.trans ce chy
        have eh : e ≠ h := by
          intro q
          rw [q] at ce
          exact hne (chain_antisymm acyc chy ce).symm
        have lbh : LocalBody C.edge (C.jungle.Anc h) h e := (S.chainK hO eO).mp ceh
        have nf : ¬ C.jungle.Anc h f := fun a => by
          rw [(hanc h f).mpr a] at hf; cases hf
        exact ((HA h (Chain.refl h)).2 e f).mpr ((h0 h hv e f).mpr ⟨lbh, eh, ed, nf⟩)
      obtain ⟨ms2, hms2⟩ : ∃ m, m = addRecs anc ms (markIrr ms h) h y x := ⟨_, rfl⟩
      rw [← hms2]
      have ms2ent : ∀ u e f, ms2.ent u e f ↔
          (ms.ent u e f ∨ (u = h ∧ ((e = y ∧ f = x) ∨ (ms.ent y e f ∧ anc h f = false)))) :=
        fun u e f => by rw [hms2]; exact Iff.rfl
      have ms2typ : ∀ u, ms2.typ u = if u = h then .irreducible else ms.typ u :=
        fun u => by rw [hms2]; rfl
      have entH : ∀ e f, ms2.ent h e f ↔ ms0.ent h e f ∨ (e = y ∧ f = x) := by
        intro e f
        rw [ms2ent]
        constructor
        · rintro (r | ⟨_, (q | ⟨r, hf⟩)⟩)
          · exact Or.inl (((HA h (Chain.refl h)).2 e f).mp r)
          · exact Or.inr q
          · exact Or.inl (((HA h (Chain.refl h)).2 e f).mp (inherit e f r hf))
        · rintro (r | q)
          · exact Or.inl (((HA h (Chain.refl h)).2 e f).mpr r)
          · exact Or.inr ⟨rfl, Or.inl q⟩
      have typH : ms2.typ h = .irreducible := by rw [ms2typ]; simp
      cases hh : (KK C verts O).hdr h with
      | none =>
        have above : ∀ u, Chain (KK C verts O) h u → u = h := by
          intro u cu
          cases cu with
          | refl _ => rfl
          | step e _ => rw [hh] at e; cases e
        have eqr : propagate anc (KK C verts O).hdr y x n none ms2 = (none, ms2) := by
          cases n <;> simp [propagate]
        rw [eqr]
        refine ⟨fun u hu _ => ?_, fun u hu => ?_⟩
        · rw [above u hu]; exact ⟨entH, typH⟩
        · have uh : u ≠ h := by
            intro q; rw [q] at hu
            rcases hu with nc | ax
            · exact nc (Chain.refl h)
            · exact nx ax
          refine ⟨by rw [ms2typ]; simp [uh], fun e f => ?_⟩
          rw [ms2ent]
          exact ⟨fun r => r.elim id (fun ⟨q, _⟩ => absurd q uh), Or.inl⟩
      | some p =>
        have lp := lamC.1 h p hh
        have chp : Chain (KK C verts O) h p := Chain.step hh (Chain.refl p)
        have chyp : Chain (KK C verts O) y p := Chain.trans chy chp
        have plt : C.jungle.pre (some p) < C.jungle.pre (some h) :=
          proper_ancestor_pre_lt' lp.1 lp.2.1
        have rkp : prk C.jungle verts p < prk C.jungle verts h :=
          prk_lt C.jungle verts ((S.memO p).mp lp.2.2) plt
        have prey : C.jungle.pre (some h) < C.jungle.pre (some y) :=
          proper_ancestor_pre_lt' (chAnc chy) hne
        have py : p ≠ y := fun q => by rw [q] at plt; omega
        have notback : ¬ Chain (KK C verts O) p h := fun c =>
          lp.2.1 (chain_antisymm acyc chp c).symm
        have HA2 : ∀ u, Chain (KK C verts O) p u →
            ms2.typ u = ms0.typ u ∧ ∀ e f, ms2.ent u e f ↔ ms0.ent u e f := by
          intro u cu
          have uh : u ≠ h := fun q => by rw [q] at cu; exact notback cu
          have hu := HA u (Chain.trans chp cu)
          refine ⟨by rw [ms2typ]; simp [uh, hu.1], fun e f => ?_⟩
          rw [ms2ent]
          exact ⟨fun r => (hu.2 e f).mp (r.elim id (fun ⟨q, _⟩ => absurd q uh)),
            fun r => Or.inl ((hu.2 e f).mpr r)⟩
        have HB2 : ∀ e f, ms2.ent y e f ↔ ms0.ent y e f := by
          intro e f
          have yh : y ≠ h := fun q => hne q.symm
          rw [ms2ent]
          exact ⟨fun r => (HB e f).mp (r.elim id (fun ⟨q, _⟩ => absurd q yh)),
            fun r => Or.inl ((HB e f).mpr r)⟩
        obtain ⟨R1, R2⟩ := ih p ms2 (by omega) chyp py HA2 HB2
        refine ⟨fun u hu nxu => ?_, fun u hu => ?_⟩
        · by_cases uh : u = h
          · rw [uh]
            obtain ⟨t, en⟩ := R2 h (Or.inl notback)
            exact ⟨fun e f => (en e f).trans (entH e f), t.trans typH⟩
          · have cu : Chain (KK C verts O) p u := by
              cases hu with
              | refl _ => exact absurd rfl uh
              | step e r => rw [hh] at e; cases e; exact r
            exact R1 u cu nxu
        · by_cases uh : u = h
          · rw [uh] at hu
            rcases hu with nc | ax
            · exact absurd (Chain.refl h) nc
            · exact absurd ax nx
          · have R2u : ¬ Chain (KK C verts O) p u ∨ C.jungle.Anc u x := by
              rcases hu with nc | ax
              · exact Or.inl fun c => nc (Chain.trans chp c)
              · exact Or.inr ax
            obtain ⟨t, en⟩ := R2 u R2u
            refine ⟨by rw [t, ms2typ]; simp [uh], fun e f => ?_⟩
            rw [en e f, ms2ent]
            exact ⟨fun r => r.elim id (fun ⟨q, _⟩ => absurd q uh), Or.inl⟩

/-- The record pre-pass of a back or cross insertion: one walk `propagateIrreducible(H[y], y, x)`
up `y`'s chain, which stops at the first stage containing `x`. -/
noncomputable abbrev insPre (C : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y n : Nat) (ms0 : MState) : MState :=
  (propagate anc (KK C verts O).hdr y x n ((KK C verts O).hdr y) ms0).2

/-- **The record pre-pass is exact outside the affected set and leaves the affected set alone.**
After one walk from `H[y]`, every stage that does not both contain `x` and hold `y` carries its
post-state records and type: a stage of `y`'s chain below the first one containing `x` has gained
the record `(x, y)` and is `IRREDUCIBLE`; every other such stage is value-unchanged.  An affected
stage keeps its pre-state records and type. -/
theorem ins_prepass (S : InsSet C C' verts O x y) (nex : ¬ C.edge x y)
    (anc : Nat → Nat → Bool) (hanc : ∀ a b, anc a b = true ↔ C.jungle.Anc a b) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts O).typ k) (n : Nat)
    (hn : prk C.jungle verts y ≤ n) :
    (∀ k ∈ verts, ¬ Aff C x y k →
      (∀ e f, (insPre C verts O anc x y n ms0).ent k e f ↔
        Records C'.edge (C'.jungle.Anc k) k f e) ∧
      (insPre C verts O anc x y n ms0).typ k = (KK C' verts O).typ k) ∧
    (∀ k, Aff C x y k →
      (∀ e f, (insPre C verts O anc x y n ms0).ent k e f ↔ ms0.ent k e f) ∧
      (insPre C verts O anc x y n ms0).typ k = ms0.typ k) := by
  classical
  have P := S.p3
  have lamC := laminarity C verts S.edgeIn S.parentIn S.memO S.sort
  have acyc := collapse_acyclic C verts S.edgeIn S.parentIn S.memO S.sort
  have yO : y ∈ O := (S.memO y).mpr S.yv
  have xy : x ≠ y := fun e => S.notAnc (by rw [e]; exact ancestor_refl' C.jungle y)
  have hself : ∀ k, C.edge k k ↔ C'.edge k k := by
    intro k
    constructor
    · intro h; exact (S.edge' k k).mpr (Or.inl h)
    · intro h
      rcases (S.edge' k k).mp h with h | ⟨a, b⟩
      · exact h
      · exact absurd (a.symm.trans b) xy
  have unchanged : ∀ k ∈ verts, ¬ Differs C C' k →
      (∀ e f, ms0.ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e) ∧
      ms0.typ k = (KK C' verts O).typ k :=
    fun k kv nd => ⟨fun e f => (h0 k kv e f).trans (rec_same nd),
      (ht0 k kv).trans (P.typ_same kv nd (hself k))⟩
  have postIrr : ∀ k ∈ verts, (∃ e f, Records C'.edge (C'.jungle.Anc k) k f e) →
      (KK C' verts O).typ k = .irreducible := fun k kv r =>
    (collapse_typ_irreducible_iff_ent _ _ k).mpr
      ((ent_ne_iff C' verts P.edgeIn P.parentIn P.memO P.sort ((P.memO k).mpr kv)).mpr r)
  have ndOut : ∀ k ∈ verts, ¬ Aff C x y k →
      (k ≠ y → LocalBody C.edge (C.jungle.Anc k) k y → ¬ C.jungle.Anc k x → False) →
      ¬ Differs C C' k := by
    intro k kv na cond
    by_cases lb : LocalBody C.edge (C.jungle.Anc k) k y
    · have nx : ¬ C.jungle.Anc k x := fun a => na ⟨a, lb⟩
      by_cases ky : k = y
      · rw [ky] at nx ⊢
        rintro (⟨v, nv⟩ | ⟨f, e, nr⟩)
        · exact nv (S.unaff_body (fun a => nx a.1) v).symm
        · exact nr ((S.rec_add nx f e).trans
            ⟨fun r => r.elim id (fun ⟨_, _, _, ne⟩ => absurd rfl ne), Or.inl⟩).symm
      · exact (cond ky lb nx).elim
    · exact ins_differs_cand S lb
  cases hy : (KK C verts O).hdr y with
  | none =>
    have eq : insPre C verts O anc x y n ms0 = ms0 := by
      show (propagate anc (KK C verts O).hdr y x n ((KK C verts O).hdr y) ms0).2 = ms0
      rw [hy]; cases n <;> simp [propagate]
    rw [eq]
    refine ⟨fun k kv na => unchanged k kv (ndOut k kv na fun ky lb _ => ?_),
      fun _ _ => ⟨fun _ _ => Iff.rfl, rfl⟩⟩
    have kO : k ∈ O := (S.memO k).mpr kv
    cases (S.chainK kO yO).mpr lb with
    | refl _ => exact ky rfl
    | step e _ => rw [hy] at e; cases e
  | some p =>
    have lp := lamC.1 y p hy
    have chyp : Chain (KK C verts O) y p := Chain.step hy (Chain.refl p)
    have plt : prk C.jungle verts p < n :=
      Nat.lt_of_lt_of_le (prk_lt C.jungle verts ((S.memO p).mp lp.2.2)
        (proper_ancestor_pre_lt' lp.1 lp.2.1)) hn
    obtain ⟨R1, R2⟩ := prop_nt_loop S nex anc hanc ms0 h0 n p ms0 plt chyp lp.2.1
      (fun _ _ => ⟨rfl, fun _ _ => Iff.rfl⟩) (fun _ _ => Iff.rfl)
    have eq : insPre C verts O anc x y n ms0 =
        (propagate anc (KK C verts O).hdr y x n (some p) ms0).2 := by
      show (propagate anc (KK C verts O).hdr y x n ((KK C verts O).hdr y) ms0).2 = _
      rw [hy]
    rw [eq]
    refine ⟨fun k kv na => ?_, fun k ak => ?_⟩
    · have kO : k ∈ O := (S.memO k).mpr kv
      by_cases inR : Chain (KK C verts O) p k ∧ ¬ C.jungle.Anc k x
      · obtain ⟨a1, a2⟩ := R1 k inR.1 inR.2
        have chyk : Chain (KK C verts O) y k := Chain.trans chyp inR.1
        have ky : k ≠ y := by
          intro q
          rw [q] at inR
          exact lp.2.1 (chain_antisymm acyc chyp inR.1).symm
        have lbk : LocalBody C.edge (C.jungle.Anc k) k y := (S.chainK kO yO).mp chyk
        have entK : ∀ e f, (propagate anc (KK C verts O).hdr y x n (some p) ms0).2.ent k e f ↔
            Records C'.edge (C'.jungle.Anc k) k f e := by
          intro e f
          rw [a1 e f, h0 k kv e f, S.rec_add inR.2 f e]
          exact or_congr_right ⟨fun ⟨a, b⟩ => ⟨b, a, lbk, fun q => ky q.symm⟩,
            fun ⟨b, a, _, _⟩ => ⟨a, b⟩⟩
        refine ⟨entK, ?_⟩
        rw [a2]
        exact (postIrr k kv ⟨y, x, (entK y x).mp ((a1 y x).mpr (Or.inr ⟨rfl, rfl⟩))⟩).symm
      · have fr := R2 k (by
          by_cases c : Chain (KK C verts O) p k
          · exact Or.inr (Classical.byContradiction fun nx => inR ⟨c, nx⟩)
          · exact Or.inl c)
        have nd := ndOut k kv na fun ky lb nx => by
          cases (S.chainK kO yO).mpr lb with
          | refl _ => exact ky rfl
          | step e rest => rw [hy] at e; cases e; exact inR ⟨rest, nx⟩
        obtain ⟨u1, u2⟩ := unchanged k kv nd
        exact ⟨fun e f => (fr.2 e f).trans (u1 e f), fr.1.trans u2⟩
    · obtain ⟨t, en⟩ := R2 k (Or.inr ak.1)
      exact ⟨en, t⟩

end

/-! ### The dispatch: claims and their record writes -/

/-- The dispatch marks a head a header: `NONHEADER` and `SELF` become `REDUCIBLE`. -/
@[expose] def markHdr (ms : MState) (g : Nat) : MState :=
  { ms with typ := fun u =>
      if u = g ∧ (ms.typ g = .nonheader ∨ ms.typ g = .self) then .reducible else ms.typ u }

section
variable (anc : Nat → Nat → Bool) (K : CState) (fuel : Nat)
  (env : Nat → Nat → MState → CollEnv)

/-- The claims of one stage `g`: each popped vertex `v` runs `propagateIrreducible(g, e, f)` for the
groups of `loopPredsActual(v, g)` outside `T(g)`, read at the current state. -/
@[expose] noncomputable def insClaim (g : Nat) (L : List Nat) (ms : MState) : MState :=
  L.foldl (fun m v => runCalls anc K g fuel (callsOf (env g v m) g v) m) ms

open Classical in
/-- The dispatch: at every affected stage, in the order `L`, mark the head and run its claims. -/
@[expose] noncomputable def insDispatch (A : Nat → Prop) (cl : Nat → List Nat) (L : List Nat)
    (ms : MState) : MState :=
  L.foldl (fun m g => if A g then insClaim anc K fuel env g (cl g) (markHdr m g) else m) ms

end

theorem mem_callsOf (E : CollEnv) (g v e f : Nat) :
    (e, f) ∈ callsOf E g v ↔
      (∃ Z, (e, Z) ∈ (v, E.pred v) :: E.recs v ∧ f ∈ Z) ∧ f ≠ e ∧ ¬ E.isBack f e ∧
        E.flhp f (some g) ≠ g ∧ ¬ E.anc g (E.flhp f (some g)) := by
  classical
  have hs : (some g : Option Nat) ≠ none := by simp
  unfold callsOf
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨x', xt, z⟩, hm, he⟩
    rw [List.mem_filter] at hm
    obtain ⟨m, na⟩ := hm
    have na' : ¬ E.anc g x' := by simpa using na
    obtain ⟨hz, ne, nb, hx', hne⟩ := (mem_loopPredsActual E v (some g) x' xt z).mp m
    rw [if_neg hs] at hx'
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    subst h1; subst h2; subst hx'
    exact ⟨hz, ne, nb, fun q => hne (by rw [q]), na'⟩
  · rintro ⟨hz, ne, nb, hne, na⟩
    refine ⟨⟨E.flhp f (some g), f, e⟩, ?_, rfl⟩
    rw [List.mem_filter]
    refine ⟨(mem_loopPredsActual E v (some g) _ f e).mpr
      ⟨hz, ne, nb, by rw [if_neg hs], fun q => hne (Option.some.inj q)⟩, by simpa using na⟩

/-- A walk never lowers a type other than by marking it `IRREDUCIBLE`. -/
theorem prop_typ_keep (anc : Nat → Nat → Bool) (K : CState) (v w : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState) (u : Nat),
      (propagate anc K.hdr v w n hh ms).2.typ u ≠ .irreducible →
        (propagate anc K.hdr v w n hh ms).2.typ u = ms.typ u := by
  classical
  intro n
  induction n with
  | zero => intro hh ms u _; rfl
  | succ n ih =>
    intro hh ms u ne
    cases hh with
    | none => rfl
    | some h =>
      by_cases a : anc h w = true
      · simp [propagate, a]
      · by_cases pr : ms.ent h v w
        · have eq : (propagate anc K.hdr v w (n + 1) (some h) ms).2 = markIrr ms h := by
            simp [propagate, a, pr]
          rw [eq] at ne ⊢
          by_cases uh : u = h
          · exfalso; apply ne; show (if u = h then _ else _) = _; rw [if_pos uh]
          · show (if u = h then _ else _) = _; rw [if_neg uh]
        · have eq : (propagate anc K.hdr v w (n + 1) (some h) ms).2 =
              (propagate anc K.hdr v w n (K.hdr h) (addRecs anc ms (markIrr ms h) h v w)).2 := by
            simp [propagate, a, pr]
          rw [eq] at ne ⊢
          have e1 := ih _ _ u ne
          rw [e1]
          have ne2 : (addRecs anc ms (markIrr ms h) h v w).typ u ≠ .irreducible :=
            fun q => ne (e1.trans q)
          show (if u = h then LoopType.irreducible else ms.typ u) = ms.typ u
          by_cases uh : u = h
          · exfalso; apply ne2; show (if u = h then _ else _) = _; rw [if_pos uh]
          · rw [if_neg uh]

theorem runCalls_typ_keep (anc : Nat → Nat → Bool) (K : CState) (g fuel : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState) (u : Nat),
      (runCalls anc K g fuel L ms).typ u ≠ .irreducible →
        (runCalls anc K g fuel L ms).typ u = ms.typ u
  | [], _, _, _ => rfl
  | c :: L, ms, u, ne => by
    have h1 := runCalls_typ_keep anc K g fuel L
      (propagate anc K.hdr c.1 c.2 (fuel + 1) (some g) ms).2 u ne
    exact h1.trans (prop_typ_keep anc K c.1 c.2 (fuel + 1) (some g) ms u (fun q => ne (h1.trans q)))

section
variable (anc : Nat → Nat → Bool) (K : CState) (fuel : Nat)
  (env : Nat → Nat → MState → CollEnv)

theorem insClaim_le (g : Nat) : ∀ (L : List Nat) (ms : MState),
    MLe ms (insClaim anc K fuel env g L ms)
  | [], ms => MLe.refl _
  | v :: L, ms => (runCalls_le anc K g fuel _ ms).trans (insClaim_le g L _)

theorem insClaim_typ_keep (g : Nat) : ∀ (L : List Nat) (ms : MState) (u : Nat),
    (insClaim anc K fuel env g L ms).typ u ≠ .irreducible →
      (insClaim anc K fuel env g L ms).typ u = ms.typ u
  | [], _, _, _ => rfl
  | v :: L, ms, u, ne => by
    have h1 := insClaim_typ_keep g L
      (runCalls anc K g fuel (callsOf (env g v ms) g v) ms) u ne
    exact h1.trans (runCalls_typ_keep anc K g fuel _ ms u (fun q => ne (h1.trans q)))

/-- **A claim writes its pairs at its stage.**  If a call `(e, f)` with `f` outside `T(g)` is among
the calls of a claimed vertex at every later state, the record is present after the claims. -/
theorem insClaim_complete (g : Nat) :
    ∀ (L : List Nat) (ms : MState) (q e f : Nat), q ∈ L →
      (∀ m, MLe ms m → (e, f) ∈ callsOf (env g q m) g q) → anc g f = false →
      (insClaim anc K fuel env g L ms).ent g e f
  | [], _, _, _, _, hq, _, _ => by cases hq
  | v :: L, ms, q, e, f, hq, hc, hf => by
    show (insClaim anc K fuel env g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)).ent g e f
    rcases List.mem_cons.mp hq with rfl | hq
    · have st := runCalls_settled anc K g fuel _ ms (e, f) (hc ms (MLe.refl _))
      rcases st with a | ⟨p, _⟩
      · rw [a] at hf; cases hf
      · exact (insClaim_le anc K fuel env g L _).1 _ _ _ p
    · exact insClaim_complete g L _ q e f hq
        (fun m le => hc m ((runCalls_le anc K g fuel _ ms).trans le)) hf

end

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- Every maintained record is a post-state record. -/
def RSound (C' : NConf Nat) (verts : List Nat) (ms : MState) : Prop :=
  ∀ u ∈ verts, ∀ e f, ms.ent u e f → Records C'.edge (C'.jungle.Anc u) u f e

/-- A stage is `IRREDUCIBLE` exactly when it carries a record. -/
def TEq (verts : List Nat) (ms : MState) : Prop :=
  ∀ u ∈ verts, (ms.typ u = .irreducible ↔ ∃ e f, ms.ent u e f)

/-- The collector environment the dispatch reads at a claim of `v` at stage `g`: post-state
predecessors, back edges into ancestors, the record sources of `v` read from the current state (every listed source
is a record, and every record with endpoints in `verts` is listed), and a
`findLoopHead` whose result lies in `T(g)` exactly when its argument does (true of every header map
whose headers are ancestors). -/
structure EnvOk (C' : NConf Nat) (verts : List Nat) (env : Nat → Nat → MState → CollEnv) :
    Prop where
  pred : ∀ g v m f z, f ∈ (env g v m).pred z ↔ C'.edge f z
  recs : ∀ g v m e f, (∃ Z, (e, Z) ∈ (env g v m).recs v ∧ f ∈ Z) → m.ent v e f
  recsC : ∀ g v m e f, e ∈ verts → f ∈ verts → m.ent v e f →
    ∃ Z, (e, Z) ∈ (env g v m).recs v ∧ f ∈ Z
  back : ∀ g v m a b, (env g v m).isBack a b → C'.jungle.Anc b a
  flhp : ∀ g v m f, f ∈ verts →
    (C'.jungle.Anc g ((env g v m).flhp f (some g)) ↔ C'.jungle.Anc g f)
  anc : ∀ g v m a b, (env g v m).anc a b ↔ C'.jungle.Anc a b

/-- One walk keeps every record sound and every type tied to its records, when the call pair is an
edge into a proper member of the start stage. -/
theorem prop_sound_inv (P : P3Set C C' verts O O) (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ C'.jungle.Anc a b) {v w : Nat} (vO : v ∈ O)
    (ew : C'.edge w v) :
    ∀ (n h : Nat) (ms : MState), h ∈ O → Chain (KK C' verts O) v h → v ≠ h →
      RSound C' verts ms → TEq verts ms →
      RSound C' verts (propagate anc (KK C' verts O).hdr v w n (some h) ms).2 ∧
      TEq verts (propagate anc (KK C' verts O).hdr v w n (some h) ms).2 := by
  classical
  have lam := laminarity C' verts P.edgeIn P.parentIn P.memO P.sort
  have acyc := collapse_acyclic C' verts P.edgeIn P.parentIn P.memO P.sort
  intro n
  induction n with
  | zero => intro h ms _ _ _ s t; exact ⟨s, t⟩
  | succ n ih =>
    intro h ms hO cvh vh s t
    by_cases a : anc h w = true
    · have eq : propagate anc (KK C' verts O).hdr v w (n + 1) (some h) ms = (some h, ms) := by
        simp [propagate, a]
      rw [eq]; exact ⟨s, t⟩
    · by_cases pr : ms.ent h v w
      · have eq : propagate anc (KK C' verts O).hdr v w (n + 1) (some h) ms =
            (some h, markIrr ms h) := by
          simp [propagate, a, pr]
        rw [eq]
        refine ⟨fun u uv e f m => s u uv e f m, fun u uv => ?_⟩
        by_cases uh : u = h
        · rw [uh]
          show (if h = h then LoopType.irreducible else ms.typ h) = _ ↔ ∃ e f, ms.ent h e f
          rw [if_pos rfl]
          exact ⟨fun _ => ⟨v, w, pr⟩, fun _ => rfl⟩
        · show (if u = h then LoopType.irreducible else ms.typ u) = _ ↔ ∃ e f, ms.ent u e f
          rw [if_neg uh]; exact t u uv
      · have step_eq : propagate anc (KK C' verts O).hdr v w (n + 1) (some h) ms =
            propagate anc (KK C' verts O).hdr v w n ((KK C' verts O).hdr h)
              (addRecs anc ms (markIrr ms h) h v w) := by
          simp [propagate, a, pr]
        rw [step_eq]
        have nf : ¬ C'.jungle.Anc h w := fun q => a ((hanc h w).mpr q)
        obtain ⟨ms2, hms2⟩ : ∃ m, m = addRecs anc ms (markIrr ms h) h v w := ⟨_, rfl⟩
        rw [← hms2]
        have ms2ent : ∀ u e f, ms2.ent u e f ↔
            (ms.ent u e f ∨ (u = h ∧ ((e = v ∧ f = w) ∨ (ms.ent v e f ∧ anc h f = false)))) :=
          fun u e f => by rw [hms2]; exact Iff.rfl
        have ms2typ : ∀ u, ms2.typ u = if u = h then .irreducible else ms.typ u :=
          fun u => by rw [hms2]; rfl
        have s2 : RSound C' verts ms2 := by
          intro u uv e f m
          rcases (ms2ent u e f).mp m with m | ⟨uh, (⟨ev, fw⟩ | ⟨m, hf⟩)⟩
          · exact s u uv e f m
          · rw [uh, ev, fw]
            exact ⟨(P.chainPost hO vO).mp cvh, vh, ew, nf⟩
          · rw [uh]
            have vv : v ∈ verts := (P.memO v).mp vO
            obtain ⟨lb, _, ed, _⟩ := s v vv e f m
            have eO : e ∈ O := (P.memO e).mpr (P.edgeIn f e ed).2
            have cev : Chain (KK C' verts O) e v := (P.chainPost vO eO).mpr lb
            have ceh : Chain (KK C' verts O) e h := cev.trans cvh
            have eh : e ≠ h := by
              intro q; rw [q] at cev
              exact vh (chain_antisymm acyc cvh cev)
            exact ⟨(P.chainPost hO eO).mp ceh, eh, ed,
              fun q => by rw [(hanc h f).mpr q] at hf; cases hf⟩
        have t2 : TEq verts ms2 := by
          intro u uv
          rw [ms2typ]
          by_cases uh : u = h
          · rw [if_pos uh]
            exact ⟨fun _ => ⟨v, w, (ms2ent u v w).mpr (Or.inr ⟨uh, Or.inl ⟨rfl, rfl⟩⟩)⟩,
              fun _ => rfl⟩
          · rw [if_neg uh, t u uv]
            exact ⟨fun ⟨e, f, m⟩ => ⟨e, f, (ms2ent u e f).mpr (Or.inl m)⟩,
              fun ⟨e, f, m⟩ => ⟨e, f, ((ms2ent u e f).mp m).elim id
                (fun ⟨q, _⟩ => absurd q uh)⟩⟩
        cases hh : (KK C' verts O).hdr h with
        | none =>
          have eqr : propagate anc (KK C' verts O).hdr v w n none ms2 = (none, ms2) := by
            cases n <;> simp [propagate]
          rw [eqr]; exact ⟨s2, t2⟩
        | some p =>
          have lp := lam.1 h p hh
          have chp : Chain (KK C' verts O) h p := Chain.step hh (Chain.refl p)
          exact ih p ms2 lp.2.2 (cvh.trans chp)
            (fun q => lp.2.1 (chain_antisymm acyc chp (by rw [← q]; exact cvh)).symm) s2 t2

theorem runCalls_inv (P : P3Set C C' verts O O) (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ C'.jungle.Anc a b) (g fuel : Nat) (gO : g ∈ O) :
    ∀ (L : List (Nat × Nat)) (ms : MState),
      (∀ c ∈ L, c.1 ∈ O ∧ Chain (KK C' verts O) c.1 g ∧ c.1 ≠ g ∧ C'.edge c.2 c.1) →
      RSound C' verts ms → TEq verts ms →
      RSound C' verts (runCalls anc (KK C' verts O) g fuel L ms) ∧
      TEq verts (runCalls anc (KK C' verts O) g fuel L ms)
  | [], _, _, s, t => ⟨s, t⟩
  | c :: L, ms, hc, s, t => by
    obtain ⟨c1O, cc, cne, ce⟩ := hc c List.mem_cons_self
    obtain ⟨s', t'⟩ := prop_sound_inv P anc hanc c1O ce (fuel + 1) g ms gO cc cne s t
    exact runCalls_inv P anc hanc g fuel gO L _ (fun d hd => hc d (List.mem_cons_of_mem _ hd)) s' t'

/-- The calls of a claimed post-state level member of `g` are edges into proper members of `g`. -/
theorem calls_ok (P : P3Set C C' verts O O) {env : Nat → Nat → MState → CollEnv}
    (E : EnvOk C' verts env) {g v : Nat} (hv : (KK C' verts O).hdr v = some g) {m : MState}
    (s : RSound C' verts m) :
    ∀ c ∈ callsOf (env g v m) g v,
      c.1 ∈ O ∧ Chain (KK C' verts O) c.1 g ∧ c.1 ≠ g ∧ C'.edge c.2 c.1 := by
  have lam := laminarity C' verts P.edgeIn P.parentIn P.memO P.sort
  have lv := lam.1 v g hv
  have vO : v ∈ O := collapse_hdr_mem (ofConfiguration_good C' verts P.edgeIn P.parentIn)
    P.memO P.sort hv
  have cvg : Chain (KK C' verts O) v g := Chain.step hv (Chain.refl g)
  rintro ⟨e, f⟩ hc
  show e ∈ O ∧ Chain (KK C' verts O) e g ∧ e ≠ g ∧ C'.edge f e
  obtain ⟨⟨Z, hZ, fZ⟩, _, _, _, _⟩ := (mem_callsOf _ g v e f).mp hc
  rcases List.mem_cons.mp hZ with h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h2] at fZ
    rw [h1]
    exact ⟨vO, cvg, fun q => lv.2.1 q.symm, (E.pred g v m f v).mp fZ⟩
  · have ent : m.ent v e f := E.recs g v m e f ⟨Z, h, fZ⟩
    obtain ⟨lb, _, ed, _⟩ := s v ((P.memO v).mp vO) e f ent
    have eO : e ∈ O := (P.memO e).mpr (P.edgeIn f e ed).2
    have cev : Chain (KK C' verts O) e v := (P.chainPost vO eO).mpr lb
    refine ⟨eO, cev.trans cvg, fun q => ?_, ed⟩
    have a1 : C'.jungle.Anc v g := by have := lb.1; rw [q] at this; exact this
    exact lv.2.1 (ancestor_antisymm' lv.1 a1)

theorem insClaim_inv (P : P3Set C C' verts O O) (anc : Nat → Nat → Bool)
    (hanc : ∀ a b, anc a b = true ↔ C'.jungle.Anc a b) (fuel : Nat)
    {env : Nat → Nat → MState → CollEnv} (E : EnvOk C' verts env) (g : Nat) (gO : g ∈ O) :
    ∀ (L : List Nat) (ms : MState), (∀ v ∈ L, (KK C' verts O).hdr v = some g) →
      RSound C' verts ms → TEq verts ms →
      RSound C' verts (insClaim anc (KK C' verts O) fuel env g L ms) ∧
      TEq verts (insClaim anc (KK C' verts O) fuel env g L ms)
  | [], _, _, s, t => ⟨s, t⟩
  | v :: L, ms, hL, s, t => by
    obtain ⟨s', t'⟩ := runCalls_inv P anc hanc g fuel gO _ ms
      (calls_ok P E (hL v List.mem_cons_self) s) s t
    exact insClaim_inv P anc hanc fuel E g gO L _ (fun w hw => hL w (List.mem_cons_of_mem _ hw))
      s' t'

/-- A chain that leaves its start has a last step into its end. -/
theorem chain_last {K : CState} {a b : Nat} (ch : Chain K a b) (ne : a ≠ b) :
    ∃ q, Chain K a q ∧ K.hdr q = some b := by
  induction ch with
  | refl _ => exact absurd rfl ne
  | @step u p w e r ih =>
    by_cases pw : p = w
    · rw [← pw]; exact ⟨u, Chain.refl u, e⟩
    · obtain ⟨q, c, hq⟩ := ih pw
      exact ⟨q, Chain.step e c, hq⟩

/-- A proper descendant of the current stage was processed before it. -/
theorem below_done {J : NJungle Nat} {O done R : List Nat} {g q : Nat}
    (sort : O.Pairwise (fun a b => J.pre (some b) < J.pre (some a)))
    (eq : O = done ++ g :: R) (qO : q ∈ O) (gq : J.Anc g q) (ne : q ≠ g) : q ∈ done := by
  rw [eq] at sort qO
  rcases List.mem_append.mp qO with h | h
  · exact h
  · exfalso
    rcases List.mem_cons.mp h with h | h
    · exact ne h
    · have lt := (List.pairwise_cons.mp (List.pairwise_append.mp sort).2.1).1 q h
      have le := anc_pre_le J gq
      omega

/-- An affected stage is a header after the insertion. -/
theorem InsSet.aff_wl (S : InsSet C C' verts O x y) {k : Nat} (ak : Aff C x y k) :
    ∃ w, w ≠ k ∧ LocalBody C'.edge (C'.jungle.Anc k) k w := by
  have hj : C'.jungle = C.jungle := S.jungle
  by_cases yk : y = k
  · refine ⟨x, fun q => S.notAnc (by rw [q, ← yk]; exact ancestor_refl' C.jungle y), ?_, ?_⟩
    · rw [hj]; exact ak.1
    · refine reach_edge ⟨by rw [hj]; exact ak.1, ancestor_refl' C'.jungle k, ?_⟩
      rw [← yk]; exact (S.edge' x y).mpr (Or.inr ⟨rfl, rfl⟩)
  · exact ⟨y, yk, S.lb_mono ak.2⟩

/-- Model of the records and types after the dispatch of a back or cross insertion: the pre-pass walk
from `H[y]`, then the claims at every affected stage in the order `O`. -/
noncomputable abbrev insRec (C C' : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y nu fuel : Nat) (env : Nat → Nat → MState → CollEnv) (cl : Nat → List Nat)
    (ms0 : MState) : MState :=
  insDispatch anc (KK C' verts O) fuel env (Aff C x y) cl O (insPre C verts O anc x y nu ms0)

/-- **The dispatch of a back or cross insertion leaves every record and type exact.**  Starting from
the exact pre-state, run the walk `propagateIrreducible(H[y], y, x)`, then at every affected stage
`g` (inner first) mark `g` a header and claim a list of its post-state level members containing every
new and every affected one, each claim running the real `propagate` on the groups
`loopPredsActual` returns outside `T(g)`.  Afterwards every record dictionary is the post-state record
set and every loop type the post-state type.  The early return of `propagate` and its fuel play no
role: each needed record is written at its own stage by the claim of its level representative. -/
theorem nontree_insert_records (S : InsSet C C' verts O x y) (nex : ¬ C.edge x y)
    (anc : Nat → Nat → Bool) (hanc : ∀ a b, anc a b = true ↔ C.jungle.Anc a b) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts O).typ k)
    (nu : Nat) (hnu : prk C.jungle verts y ≤ nu) (fuel : Nat)
    {env : Nat → Nat → MState → CollEnv} (E : EnvOk C' verts env) (cl : Nat → List Nat)
    (hcl1 : ∀ g v, Aff C x y g → v ∈ cl g → (KK C' verts O).hdr v = some g)
    (hcl2 : ∀ g v, Aff C x y g → (KK C' verts O).hdr v = some g →
      ((KK C verts O).hdr v ≠ some g ∨ Aff C x y v) → v ∈ cl g) :
    (∀ k ∈ verts, ∀ e f, (insRec C C' verts O anc x y nu fuel env cl ms0).ent k e f ↔
      Records C'.edge (C'.jungle.Anc k) k f e) ∧
    (∀ k ∈ verts, (insRec C C' verts O anc x y nu fuel env cl ms0).typ k =
      (KK C' verts O).typ k) := by
  classical
  have P := S.p3
  have hj : C'.jungle = C.jungle := S.jungle
  have hanc' : ∀ a b, anc a b = true ↔ C'.jungle.Anc a b := by rw [hj]; exact hanc
  have lam := laminarity C' verts P.edgeIn P.parentIn P.memO P.sort
  have nd1 : O.Nodup := P.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  obtain ⟨PP1, PP2⟩ := ins_prepass S nex anc hanc ms0 h0 ht0 nu hnu
  have postIrr : ∀ k ∈ verts, (∃ e f, Records C'.edge (C'.jungle.Anc k) k f e) ↔
      (KK C' verts O).typ k = .irreducible := fun k kv =>
    ((ent_ne_iff C' verts P.edgeIn P.parentIn P.memO P.sort ((P.memO k).mpr kv)).symm).trans
      (collapse_typ_irreducible_iff_ent _ _ k).symm
  have preIrr : ∀ k ∈ verts, (∃ e f, Records C.edge (C.jungle.Anc k) k f e) ↔
      (KK C verts O).typ k = .irreducible := fun k kv =>
    ((ent_ne_iff C verts S.edgeIn S.parentIn S.memO S.sort ((S.memO k).mpr kv)).symm).trans
      (collapse_typ_irreducible_iff_ent _ _ k).symm
  have recMono : ∀ k ∈ verts, ∀ e f, Records C.edge (C.jungle.Anc k) k f e →
      Records C'.edge (C'.jungle.Anc k) k f e := by
    intro k kv e f ⟨lb, ne, ed, na⟩
    exact ⟨S.lb_mono lb, ne, (S.edge' f e).mpr (Or.inl ed), by rw [hj]; exact na⟩
  -- the invariant after the stages `done`
  let Inv : List Nat → MState → Prop := fun done ms =>
    MLe (insPre C verts O anc x y nu ms0) ms ∧ RSound C' verts ms ∧ TEq verts ms ∧
    (∀ u ∈ verts, ms.typ u ≠ .irreducible →
      (¬ Aff C x y u → ms.typ u = (insPre C verts O anc x y nu ms0).typ u) ∧ (u ∈ done → Aff C x y u → ms.typ u = .reducible)) ∧
    (∀ u ∈ done, Aff C x y u → ∀ e f, Records C'.edge (C'.jungle.Anc u) u f e → ms.ent u e f)
  have I0 : Inv [] (insPre C verts O anc x y nu ms0) := by
    refine ⟨MLe.refl _, fun u uv e f m => ?_, fun u uv => ?_,
      fun u _ _ => ⟨fun _ => rfl, fun h => by cases h⟩, fun u h => by cases h⟩
    · by_cases au : Aff C x y u
      · exact recMono u uv e f ((h0 u uv e f).mp (((PP2 u au).1 e f).mp m))
      · exact ((PP1 u uv au).1 e f).mp m
    · by_cases au : Aff C x y u
      · rw [(PP2 u au).2, ht0 u uv, ← preIrr u uv]
        exact ⟨fun ⟨e, f, r⟩ => ⟨e, f, ((PP2 u au).1 e f).mpr ((h0 u uv e f).mpr r)⟩,
          fun ⟨e, f, m⟩ => ⟨e, f, (h0 u uv e f).mp (((PP2 u au).1 e f).mp m)⟩⟩
      · rw [(PP1 u uv au).2, ← postIrr u uv]
        exact ⟨fun ⟨e, f, r⟩ => ⟨e, f, ((PP1 u uv au).1 e f).mpr r⟩,
          fun ⟨e, f, m⟩ => ⟨e, f, ((PP1 u uv au).1 e f).mp m⟩⟩
  have step : ∀ (done R : List Nat) (g : Nat) (ms : MState), O = done ++ g :: R → Inv done ms →
      Inv (done ++ [g]) (if Aff C x y g then
        insClaim anc (KK C' verts O) fuel env g (cl g) (markHdr ms g) else ms) := by
    intro done R g ms eq ⟨a, b, c, d, e⟩
    have gO : g ∈ O := by rw [eq]; simp
    have gv : g ∈ verts := (P.memO g).mp gO
    by_cases ag : Aff C x y g
    · rw [if_pos ag]
      obtain ⟨m0, hm0⟩ : ∃ m, m = markHdr ms g := ⟨_, rfl⟩
      rw [← hm0]
      have m0ent : ∀ u e f, m0.ent u e f ↔ ms.ent u e f := fun _ _ _ => by rw [hm0]; exact Iff.rfl
      have m0typ : ∀ u, m0.typ u =
          if u = g ∧ (ms.typ g = .nonheader ∨ ms.typ g = .self) then .reducible else ms.typ u :=
        fun _ => by rw [hm0]; rfl
      have m0irr : ∀ u, m0.typ u = .irreducible ↔ ms.typ u = .irreducible := by
        intro u
        rw [m0typ]
        by_cases h : u = g ∧ (ms.typ g = .nonheader ∨ ms.typ g = .self)
        · rw [if_pos h, h.1]
          constructor
          · intro q; cases q
          · intro q; rcases h.2 with h2 | h2 <;> rw [h2] at q <;> cases q
        · rw [if_neg h]
      have le0 : MLe ms m0 := ⟨fun _ _ _ m => (m0ent _ _ _).mpr m, fun u m => (m0irr u).mpr m⟩
      have s0 : RSound C' verts m0 := fun u uv e f m => b u uv e f ((m0ent _ _ _).mp m)
      have t0 : TEq verts m0 := fun u uv => (m0irr u).trans ((c u uv).trans
        ⟨fun ⟨e, f, m⟩ => ⟨e, f, (m0ent _ _ _).mpr m⟩, fun ⟨e, f, m⟩ => ⟨e, f, (m0ent _ _ _).mp m⟩⟩)
      obtain ⟨s1, t1⟩ := insClaim_inv P anc hanc' fuel E g gO (cl g) m0
        (fun v hv => hcl1 g v ag hv) s0 t0
      have le1 := insClaim_le anc (KK C' verts O) fuel env g (cl g) m0
      refine ⟨a.trans (le0.trans le1), s1, t1, fun u uv ne => ?_, fun u hu au => ?_⟩
      · have k1 := insClaim_typ_keep anc (KK C' verts O) fuel env g (cl g) m0 u ne
        rw [k1]
        rw [k1] at ne
        by_cases ug : u = g
        · refine ⟨fun na => absurd (by rw [ug]; exact ag) na, fun _ _ => ?_⟩
          rw [m0typ, ug]
          rw [m0typ, ug] at ne
          cases ht : ms.typ g with
          | nonheader => simp [ht]
          | self => simp [ht]
          | reducible => simp [ht]
          | irreducible => simp [ht] at ne
        · rw [m0typ, if_neg (fun h => ug h.1)]
          rw [m0typ, if_neg (fun h => ug h.1)] at ne
          refine ⟨(d u uv ne).1, fun hu au => (d u uv ne).2 ?_ au⟩
          rcases List.mem_append.mp hu with h | h
          · exact h
          · exact absurd (List.mem_singleton.mp h) ug
      · intro e' f' r
        rcases List.mem_append.mp hu with hu | hu
        · exact (le0.trans le1).1 _ _ _ (e u hu au e' f' r)
        · rw [List.mem_singleton.mp hu] at r ⊢
          -- completeness at `g`
          by_cases old : Records C.edge (C.jungle.Anc g) g f' e'
          · exact (a.trans (le0.trans le1)).1 _ _ _ (((PP2 g ag).1 e' f').mpr ((h0 g gv e' f').mpr old))
          · obtain ⟨lb, ne, ed, na⟩ := r
            have naC : ¬ C.jungle.Anc g f' := by rw [← hj]; exact na
            have edC : C.edge f' e' := by
              rcases (S.edge' f' e').mp ed with h | ⟨h1, _⟩
              · exact h
              · exact absurd (by rw [h1]; exact ag.1) naC
            have newm : ¬ LocalBody C.edge (C.jungle.Anc g) g e' := fun l => old ⟨l, ne, edC, naC⟩
            have e'v : e' ∈ verts := (P.edgeIn f' e' ed).2
            have f'v : f' ∈ verts := (P.edgeIn f' e' ed).1
            have e'O : e' ∈ O := (P.memO e').mpr e'v
            have ceg : Chain (KK C' verts O) e' g := (P.chainPost gO e'O).mpr lb
            obtain ⟨q, ceq, hq⟩ := chain_last ceg ne
            have lq := lam.1 q g hq
            have qO : q ∈ O := collapse_hdr_mem (ofConfiguration_good C' verts P.edgeIn P.parentIn)
              P.memO P.sort hq
            have qcl : q ∈ cl g := by
              refine hcl2 g q ag hq (Classical.byContradiction fun hn => ?_)
              have hn' : (KK C verts O).hdr q = some g ∧ ¬ Aff C x y q := by
                constructor
                · exact Classical.byContradiction fun h => hn (Or.inl h)
                · exact fun h => hn (Or.inr h)
              apply newm
              have cqg : Chain (KK C verts O) q g := Chain.step hn'.1 (Chain.refl g)
              by_cases eq' : e' = q
              · rw [eq']; exact (S.chainK gO qO).mp cqg
              · have lbq : LocalBody C'.edge (C'.jungle.Anc q) q e' := (P.chainPost qO e'O).mp ceq
                have lbq' := (S.unaff_body hn'.2 e').mp lbq
                exact (S.chainK gO e'O).mp (((S.chainK qO e'O).mpr lbq').trans cqg)
            have qdone : q ∈ done := below_done P.sort eq qO lq.1 (fun h => lq.2.1 h.symm)
            -- the claimed representative's records are complete at every later state
            have qcomp : ∀ m, MLe m0 m → ∀ e f, Records C'.edge (C'.jungle.Anc q) q f e →
                m.ent q e f := by
              intro m lm e2 f2 r2
              have qv : q ∈ verts := (P.memO q).mp qO
              by_cases aq : Aff C x y q
              · exact (le0.trans lm).1 _ _ _ (e q qdone aq e2 f2 r2)
              · exact (a.trans (le0.trans lm)).1 _ _ _ (((PP1 q qv aq).1 e2 f2).mpr r2)
            have gq : C'.jungle.Anc g q := lq.1
            have naq : ¬ C'.jungle.Anc q f' := fun h => na (ancestor_trans' gq h)
            refine insClaim_complete anc (KK C' verts O) fuel env g (cl g) m0 q e' f' qcl
              (fun m lm => ?_) (by
                cases h : anc g f'
                · rfl
                · exact absurd ((hanc' g f').mp h) na)
            refine (mem_callsOf _ g q e' f').mpr ⟨?_, fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
            · by_cases eq' : e' = q
              · refine ⟨(env g q m).pred q, by rw [eq']; exact List.mem_cons_self, ?_⟩
                exact (E.pred g q m f' q).mpr (by rw [← eq']; exact ed)
              · obtain ⟨Z, hZ, fZ⟩ := E.recsC g q m e' f' ((P.memO e').mp e'O) f'v
                  (qcomp m lm e' f' ⟨(P.chainPost qO e'O).mp ceq, eq', ed, naq⟩)
                exact ⟨Z, List.mem_cons_of_mem _ hZ, fZ⟩
            · rw [h] at na; exact na lb.1
            · exact na (ancestor_trans' lb.1 (E.back g q m f' e' h))
            · exact na ((E.flhp g q m f' f'v).mp (by rw [h]; exact ancestor_refl' C'.jungle g))
            · intro h
              exact na ((E.flhp g q m f' f'v).mp ((E.anc g q m _ _).mp h))
    · rw [if_neg ag]
      refine ⟨a, b, c, fun u uv ne => ⟨(d u uv ne).1, fun hu au => ?_⟩, fun u hu au => ?_⟩
      · rcases List.mem_append.mp hu with h | h
        · exact (d u uv ne).2 h au
        · rw [List.mem_singleton.mp h] at au; exact absurd au ag
      · rcases List.mem_append.mp hu with h | h
        · exact e u h au
        · rw [List.mem_singleton.mp h] at au; exact absurd au ag
  have loop : ∀ (R done : List Nat) (ms : MState), O = done ++ R → Inv done ms →
      Inv O (R.foldl (fun m g => if Aff C x y g then
        insClaim anc (KK C' verts O) fuel env g (cl g) (markHdr m g) else m) ms) := by
    intro R
    induction R with
    | nil => intro done ms eq I; rw [List.append_nil] at eq; rw [eq]; exact I
    | cons g R ih =>
      intro done ms eq I
      exact ih (done ++ [g]) _ (by rw [eq]; simp) (step done R g ms eq I)
  obtain ⟨a, b, c, d, e⟩ := loop O [] (insPre C verts O anc x y nu ms0) rfl I0
  have ex : ∀ k ∈ verts, ∀ e f, (insRec C C' verts O anc x y nu fuel env cl ms0).ent k e f ↔
      Records C'.edge (C'.jungle.Anc k) k f e := by
    intro k kv e' f'
    refine ⟨b k kv e' f', fun r => ?_⟩
    by_cases ak : Aff C x y k
    · exact e k ((P.memO k).mpr kv) ak e' f' r
    · exact a.1 _ _ _ (((PP1 k kv ak).1 e' f').mpr r)
  refine ⟨ex, fun k kv => ?_⟩
  by_cases ti : (insRec C C' verts O anc x y nu fuel env cl ms0).typ k = .irreducible
  · rw [ti]
    obtain ⟨e', f', m⟩ := (c k kv).mp ti
    exact ((postIrr k kv).mp ⟨e', f', (ex k kv e' f').mp m⟩).symm
  · obtain ⟨d1, d2⟩ := d k kv ti
    by_cases ak : Aff C x y k
    · refine (d2 ((P.memO k).mpr kv) ak).trans ?_
      have kO : k ∈ O := (P.memO k).mpr kv
      have post0 : (KK C' verts O).ent k = [] := Classical.byContradiction fun h => by
        obtain ⟨e', f', r⟩ :=
          (ent_ne_iff C' verts P.edgeIn P.parentIn P.memO P.sort kO).mp h
        exact ti ((c k kv).mpr ⟨e', f', (ex k kv e' f').mpr r⟩)
      rw [collapse_typ_retype (Flow.ofConfiguration C' verts) nd1 kO, post0]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      unfold retype
      rw [if_neg ((wl_ne_iff C' verts P.edgeIn k).mpr (S.aff_wl ak))]
    · exact (d1 ak).trans (PP1 k kv ak).2

end

end LNF.Irreducible
