module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase4Exact
import LNF.Irreducible.PrefixFacts

public section

/-! Insertion-side Phase 4 (`irred:thm:r5ins`).

Model.  `All` is the full candidate set (`CandSetIns`), `done = O` after Phase 3, `M` the maintained
map `mixMap … O …`, `body` the rebuilt bodies, and the program's `corrected` set is the candidate
stages inside the repair region `T'(y)` (`insCorr`); the stages strictly above `y` are rebuilt by
the dispatch tail, not by Phase 3, and are not `corrected` at sweep time.  The sweep visits `T'(y)`
under the staleness guard `v ∉ loopBody ∧ M[v] ∈ corrected`.

Results: containment (every stale vertex lies in `T'(y)`), exactness of the lift (the landing is
the post-state committed header whenever it lies in `T'(y)` or the chain is exhausted; otherwise a
tail-owned `J'`-ancestor of `y`), pointer-only (a landing inside the region is a value-unchanged
non-candidate), and the post-sweep precondition of the dispatch tail (no dangling reference to a
corrected stage from an unclaimed vertex). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The normalization climb with a smaller corrected set `corr4 = corr ∧ R`, `R` closed under
descent, agrees with the full climb whenever the full landing lies in `R`; otherwise it stops at the
first visited stage outside `R`. -/
theorem R_of_land (M : Nat → Option Nat) (corr : Nat → Bool) (R : Nat → Prop)
    (hup : ∀ a b, M a = some b → R b → R a) :
    ∀ k a o, normLand M corr k (some a) = some o → R o → R a := by
  intro k
  induction k with
  | zero => intro a o e ro; simp only [normLand, Option.some.injEq] at e; subst e; exact ro
  | succ k ih =>
    intro a o e ro
    by_cases c : corr a = true
    · simp only [normLand, c, ite_true] at e
      cases hM : M a with
      | none => rw [hM] at e; cases k <;> simp [normLand] at e
      | some b =>
        rw [hM] at e
        exact hup a b hM (ih b o e ro)
    · simp only [normLand, c] at e
      simp at e; subst e; exact ro

theorem normLand_R (M : Nat → Option Nat) (corr corr4 : Nat → Bool) (R : Nat → Prop)
    (h4 : ∀ p, corr4 p = true ↔ (corr p = true ∧ R p))
    (hup : ∀ a b, M a = some b → R b → R a) :
    ∀ k a o, normLand M corr k (some a) = some o → R o →
      normLand M corr4 k (some a) = some o := by
  intro k
  induction k with
  | zero => intro a o e _; exact e
  | succ k ih =>
    intro a o e ro
    have ra := R_of_land M corr R hup (k + 1) a o e ro
    by_cases c : corr a = true
    · have c4 : corr4 a = true := (h4 a).mpr ⟨c, ra⟩
      simp only [normLand, c, ite_true] at e
      simp only [normLand, c4, ite_true]
      cases hM : M a with
      | none => rw [hM] at e; cases k <;> simp [normLand] at e
      | some b => rw [hM] at e; exact ih b o e ro
    · have c4 : corr4 a = false := Bool.eq_false_iff.mpr (fun h => c ((h4 a).mp h).1)
      simp only [normLand, c] at e
      simp only [normLand, c4]
      simpa using e

theorem normLand_sub (M : Nat → Option Nat) (corr corr4 : Nat → Bool) (R : Nat → Prop)
    (Up : Nat → Nat → Prop) (upr : ∀ a, Up a a)
    (upt : ∀ a b c, Up a b → Up b c → Up a c)
    (h4 : ∀ p, corr4 p = true ↔ (corr p = true ∧ R p))
    (hM : ∀ a b, M a = some b → Up b a) :
    ∀ k a o', normLand M corr4 k (some a) = o' →
      o' = normLand M corr k (some a) ∨
        ∃ o'', o' = some o'' ∧ corr o'' = true ∧ ¬ R o'' ∧ Up o'' a := by
  intro k
  induction k with
  | zero => intro a o' e; left; simp only [normLand] at e ⊢; exact e.symm
  | succ k ih =>
    intro a o' e
    by_cases c4 : corr4 a = true
    · have c : corr a = true := ((h4 a).mp c4).1
      simp only [normLand, c4, ite_true] at e
      simp only [normLand, c, ite_true]
      cases hMa : M a with
      | none =>
        rw [hMa] at e
        left
        rw [← e]
        cases k <;> rfl
      | some b =>
        rw [hMa] at e
        rcases ih b o' e with l | ⟨o'', eo, co, nr, up⟩
        · exact Or.inl l
        · exact Or.inr ⟨o'', eo, co, nr, upt _ _ _ up (hM a b hMa)⟩
    · have c4f : corr4 a = false := by simpa using c4
      simp only [normLand, c4f] at e
      simp at e
      subst e
      by_cases c : corr a = true
      · right
        refine ⟨a, rfl, c, fun ra => c4 ((h4 a).mpr ⟨c, ra⟩), upr a⟩
      · left
        have cf : corr a = false := by simpa using c
        simp [normLand, cf]

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- Descent along the pre-state jungle is, up to re-hung vertices (which lie in `T'(y)`), descent
along the post-state jungle. -/
theorem ins_anc_key (U : InsUpdate C C' x y) {a b : Nat} (hb : C.jungle.Anc a b) :
    C'.jungle.Anc a b ∨ ∃ w, C'.jungle.parent w ≠ C.jungle.parent w ∧ C'.jungle.Anc w b := by
  induction hb with
  | refl => exact Or.inl (ancestor_refl' C'.jungle a)
  | @tail b c path e ih =>
    by_cases same : C'.jungle.parent c = C.jungle.parent c
    · have e' : C'.jungle.parent c = some b := by
        have : C.jungle.parent c = some b := e
        rw [same]; exact this
      rcases ih with h | ⟨w, mw, hw⟩
      · exact Or.inl (Reach.tail h e')
      · exact Or.inr ⟨w, mw, Reach.tail hw e'⟩
    · exact Or.inr ⟨c, same, ancestor_refl' C'.jungle c⟩

section
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
  (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)

include D hsig hsig0 hBk in
/-- Every entry of the final-state maintained map is a proper post-state ancestor in the vertex
set. -/
theorem mixfin_entry {u p : Nat} (e : mixMap C C' verts Oc O All sig u = some p) :
    C'.jungle.Anc p u ∧ p ≠ u ∧ p ∈ verts := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  by_cases bt : bodyOf' C' verts O All u = true
  · obtain ⟨w, hd0, aw⟩ := bodyOf'_true.mp bt
    have hd : (KK C' verts O).hdr u = some w := hd0
    rw [mix_claim (Oc := Oc) hd aw] at e
    cases e
    have l := lamC'.1 u p hd
    exact ⟨l.1, l.2.1, (D.memO p).mp l.2.2⟩
  · have bf : bodyOf' C' verts O All u = false := by simpa using bt
    have ch := mix_P1 D All sig hsig hsig0 (done := O) (Oc := Oc) bf e
    rw [mix_base bf] at e
    unfold baseMap at e
    by_cases au : All u
    · rw [if_pos au] at e
      cases hk : (KK C verts Oc).hdr u with
      | none => rw [hsig0 u hk] at e; cases e
      | some h1 =>
        obtain ⟨lam, nl⟩ := nca_existsO C'.jungle u h1
        have hs := hsig u h1 lam au hk nl
        rw [e] at hs
        refine ⟨ancO_some.mp (ancO_trans (hs.2 p rfl).1 nl.1), ?_, ?_⟩
        · intro eq
          subst eq
          exact collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc p h1 hk hs.1.1
        · have uOc : u ∈ Oc := (D.memOc u).mpr ((D.memOc u).mp
            (collapse_hdr_mem (ofConfiguration_good C verts D.edgeIn' D.parentIn') D.memOc D.sortc hk))
          exact (D.memOc p).mp (chain_mem_O (fun v q e' => (lamC.1 v q e').2.2) ch uOc)
    · rw [if_neg au] at e
      refine ⟨?_, (lamC.1 u p e).2.1, (D.memOc p).mp (lamC.1 u p e).2.2⟩
      by_cases a : C'.jungle.Anc p u
      · exact a
      · exact absurd (hBk u p e a) au

include D hsig hsig0 in
/-- No corrected stage is stale: an unclaimed candidate points at its static target. -/
theorem mixfin_nocorrstale (R : Nat → Prop) :
    NoCorrStale (fun _ => True) (mixMap C C' verts Oc O All sig)
      (corrOf O (fun p => All p ∧ R p)) (bodyOf' C' verts O All) := by
  classical
  intro a ca ⟨_, ba, c, hc, cc⟩
  have ca' : a ∈ O ∧ All a ∧ R a := by unfold corrOf at ca; simpa using ca
  have cc' : c ∈ O ∧ All c ∧ R c := by unfold corrOf at cc; simpa using cc
  have corrA : corrOf O All a = true := by unfold corrOf; simp [ca'.1, ca'.2.1]
  exact mix_hsigma D All sig hsig hsig0 (done := O) corrA ba hc cc'.2.1

include D hsig hsig0 in
/-- **Containment.**  A stale vertex (unclaimed, entry a corrected stage of the repair region) lies in
`T'(y)`. -/
theorem ins_contain (U : InsUpdate C C' x y) {u c0 : Nat} (uv : u ∈ verts)
    (bf : bodyOf' C' verts O All u = false)
    (e : mixMap C C' verts Oc O All sig u = some c0)
    (cc : corrOf O (fun p => All p ∧ C'.jungle.Anc y p) c0 = true) : C'.jungle.Anc y u := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have cc' : c0 ∈ O ∧ All c0 ∧ C'.jungle.Anc y c0 := by unfold corrOf at cc; simpa using cc
  have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
  have mb' := mb
  unfold baseMap at mb'
  by_cases au : All u
  · exfalso
    have corrU : corrOf O All u = true := by unfold corrOf; simp [(D.memO u).mpr uv, au]
    exact mix_hsigma D All sig hsig hsig0 (done := O) corrU bf e cc'.2.1
  · rw [if_neg au] at mb'
    have e1 : (KK C verts Oc).hdr u = some c0 := by rw [← mb']; exact e
    have jc : C.jungle.Anc c0 u := (lamC.1 u c0 e1).1
    rcases ins_anc_key U jc with h | ⟨w, mw, hw⟩
    · exact ancestor_trans' cc'.2.2 h
    · exact ancestor_trans' (U.d3 w mw) hw

/-- The Phase-4 sweep over the list `l`: visit each vertex under the staleness guard
`v ∉ loopBody ∧ M[v] ∈ corrected`, with `corrected` the candidate stages inside the repair region
`R`. -/
@[expose] noncomputable def regSweep (C C' : NConf Nat) (verts Oc O : List Nat) (All : Nat → Prop)
    (sig : Nat → Option Nat) (R : Nat → Prop) (F : Nat) (l : List Nat) : Nat → Option Nat :=
  sweepRun (fun _ => True) (corrOf O (fun p => All p ∧ R p))
    (bodyOf' C' verts O All) F (mixMap C C' verts Oc O All sig) l

/-- The lift clauses of R5/R5′ at a vertex `u` (see `reg_phase4`): `R` is the repair region, `Out`
describes where a tail-owned landing outside the region lies. -/
@[expose] def Reg4 (C C' : NConf Nat) (verts Oc O : List Nat) (All : Nat → Prop)
    (sig : Nat → Option Nat) (R Out : Nat → Prop) (F : Nat) (l : List Nat) (u : Nat) : Prop :=
  ((bodyOf' C' verts O All u = false → ∀ c0, mixMap C C' verts Oc O All sig u = some c0 →
        corrOf O (fun p => All p ∧ R p) c0 = true →
        regSweep C C' verts Oc O All sig R F l u =
          normLand (mixMap C C' verts Oc O All sig) (corrOf O (fun p => All p ∧ R p))
            F (some c0) ∧
        (regSweep C C' verts Oc O All sig R F l u = (KK C' verts O).hdr u ∨
          ∃ o, regSweep C C' verts Oc O All sig R F l u = some o ∧ All o ∧ ¬ R o ∧ Out o) ∧
        ∀ o, regSweep C C' verts Oc O All sig R F l u = some o → R o →
          o ∈ verts ∧ ¬ All o ∧ ¬ BDiffers C C' o) ∧
     (¬ (bodyOf' C' verts O All u = false ∧ ∃ c0, mixMap C C' verts Oc O All sig u = some c0 ∧
        corrOf O (fun p => All p ∧ R p) c0 = true) →
        regSweep C C' verts Oc O All sig R F l u = mixMap C C' verts Oc O All sig u) ∧
     (bodyOf' C' verts O All u = false → ∀ o, regSweep C C' verts Oc O All sig R F l u = some o →
        corrOf O (fun p => All p ∧ R p) o = false))

include D hsig hsig0 hBk in
/-- **Lift exactness of the Phase-4 sweep, region-generic.**  Given that the sweep visits the stale
vertex `u` (`hvis`: cone completeness for deletion, containment for insertion), the sequential
sweep lifts it by the normalization climb to its post-state committed header, unless the chain leaves
the repair region `R` (then to a tail-owned candidate outside it); the sweep touches no non-stale
vertex; no unclaimed vertex keeps a pointer at a corrected stage; and a landing inside `R` is a
value-unchanged non-candidate (pointer-only lift). -/
theorem reg_phase4
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (R Out : Nat → Prop)
    (hout : ∀ o c0, C'.jungle.Anc o c0 → R c0 → ¬ R o → Out o)
    (l : List Nat) {u : Nat} (uv : u ∈ verts)
    (hvis : bodyOf' C' verts O All u = false → ∀ c0, mixMap C C' verts Oc O All sig u = some c0 →
      corrOf O (fun p => All p ∧ R p) c0 = true → u ∈ l) :
    Reg4 C C' verts Oc O All sig R Out F l u := by
  unfold Reg4
  classical
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  have ent : ∀ a b, mixMap C C' verts Oc O All sig a = some b →
      C'.jungle.Anc b a ∧ b ≠ a ∧ b ∈ verts :=
    fun a b e => mixfin_entry D All sig hsig hsig0 hBk e
  have hpre : ∀ a b, mixMap C C' verts Oc O All sig a = some b →
      C'.jungle.pre (some b) < C'.jungle.pre (some a) :=
    fun a b e => proper_ancestor_pre_lt' (ent a b e).1 (ent a b e).2.1
  have fo : FuelOk (mixMap C C' verts Oc O All sig)
      (corrOf O (fun p => All p ∧ R p)) F (fun a => prk C'.jungle verts a < F) :=
    fuelOk_of_pre _ _ F (fun a => prk C'.jungle verts a)
      (fun a b e => prk_lt C'.jungle verts (ent a b e).2.2 (hpre a b e))
  have en : EntriesIn (mixMap C C' verts Oc O All sig)
      (corrOf O (fun p => All p ∧ R p)) (fun a => prk C'.jungle verts a < F) :=
    fun v c e _ => hF c (ent v c e).2.2
  have ncs := mixfin_nocorrstale D All sig hsig hsig0 R
  have sw : regSweep C C' verts Oc O All sig R F l u =
      if u ∈ l then phase4Pt (fun _ => True) (mixMap C C' verts Oc O All sig)
        (corrOf O (fun p => All p ∧ R p)) (bodyOf' C' verts O All) F u
      else mixMap C C' verts Oc O All sig u :=
    sweepRun_eq l _ fo en ncs u
  generalize hMd : mixMap C C' verts Oc O All sig = M at *
  generalize hcd : corrOf O (fun p => All p ∧ R p) = corr4 at *
  have h4 : ∀ p, corr4 p = true ↔ (corrOf O All p = true ∧ R p) := by
    intro p; rw [← hcd]; simp only [corrOf]; simp [and_assoc]
  have c4c : ∀ p, corr4 p = true → corrOf O All p = true :=
    fun p h => ((h4 p).mp h).1
  have pt_stale : ∀ c0, bodyOf' C' verts O All u = false → M u = some c0 → corr4 c0 = true →
      phase4Pt (fun _ => True) M corr4 (bodyOf' C' verts O All) F u =
        normLand M corr4 F (some c0) := by
    intro c0 bf e cc
    unfold phase4Pt
    rw [e]
    simp [bf, cc]
  have pt_non : ¬ (bodyOf' C' verts O All u = false ∧ ∃ c0, M u = some c0 ∧ corr4 c0 = true) →
      phase4Pt (fun _ => True) M corr4 (bodyOf' C' verts O All) F u = M u := by
    intro ns
    unfold phase4Pt
    cases e : M u with
    | none => rfl
    | some c =>
      simp only [true_and]
      have : ¬ (bodyOf' C' verts O All u = false ∧ corr4 c = true) :=
        fun h => ns ⟨h.1, c, e, h.2⟩
      simp only [this, ite_false]
  refine ⟨?_, ?_, ?_⟩
  · intro bf c0 e cc
    have inl : u ∈ l := hvis bf c0 e cc
    have eq1 : regSweep C C' verts Oc O All sig R F l u = normLand M corr4 F (some c0) := by
      rw [sw, if_pos inl]; exact pt_stale c0 bf e cc
    have full : normLand M (corrOf O All) F (some c0) = (KK C' verts O).hdr u := by
      rw [← hMd]
      exact stale_lift D All sig hsig hsig0 hcov hB F hF uv bf (by rw [← hMd] at e; exact e)
        (c4c c0 cc)
    have sub := normLand_sub M (corrOf O All) corr4 R
      (fun a b => C'.jungle.Anc a b) (ancestor_refl' C'.jungle) (fun a b c => ancestor_trans') h4
      (fun a b e' => (ent a b e').1) F c0 _ rfl
    have yc0 : R c0 := ((h4 c0).mp cc).2
    have cases' : normLand M corr4 F (some c0) = (KK C' verts O).hdr u ∨
        ∃ o, normLand M corr4 F (some c0) = some o ∧ All o ∧ ¬ R o ∧ Out o := by
      rcases sub with l1 | ⟨o2, eo, co, nr, up⟩
      · exact Or.inl (l1.trans full)
      · refine Or.inr ⟨o2, eo, ?_, nr, hout o2 c0 up yc0 nr⟩
        have : o2 ∈ O ∧ All o2 := by unfold corrOf at co; simpa using co
        exact this.2
    refine ⟨eq1, ?_, ?_⟩
    · rw [eq1]; exact cases'
    · intro o eo ro
      rw [eq1] at eo
      have fc := fo c0 o (hF c0 (ent u c0 e).2.2) eo
      have ov : o ∈ O := by
        rcases cases' with l1 | ⟨o2, e2, _, nr, _⟩
        · exact (lamC'.1 u o (by rw [← l1]; exact eo)).2.2
        · rw [eo] at e2; cases e2; exact absurd ro nr
      have na : ¬ All o := fun al => by
        have : corr4 o = true := (h4 o).mpr ⟨by unfold corrOf; simp [ov, al], ro⟩
        rw [fc] at this; cases this
      exact ⟨(D.memO o).mp ov, na, hcov o ov na⟩
  · intro ns
    rw [sw]
    by_cases inl : u ∈ l
    · rw [if_pos inl]; exact pt_non ns
    · rw [if_neg inl]
  · intro bf o eo
    by_cases st : ∃ c0, M u = some c0 ∧ corr4 c0 = true
    · obtain ⟨c0, e, cc⟩ := st
      have inl : u ∈ l := hvis bf c0 e cc
      rw [sw, if_pos inl, pt_stale c0 bf e cc] at eo
      exact fo c0 o (hF c0 (ent u c0 e).2.2) eo
    · have ns : ¬ (bodyOf' C' verts O All u = false ∧ ∃ c0, M u = some c0 ∧ corr4 c0 = true) :=
        fun h => st h.2
      have : regSweep C C' verts Oc O All sig R F l u = M u := by
        rw [sw]
        by_cases inl : u ∈ l
        · rw [if_pos inl]; exact pt_non ns
        · rw [if_neg inl]
      rw [this] at eo
      exact Bool.eq_false_iff.mpr (fun h => st ⟨o, eo, h⟩)

/-- The conclusion of R5′ at a vertex `u`: containment in `T'(y)` and the region lift clauses. -/
@[expose] def Ins4 (C C' : NConf Nat) (verts Oc O : List Nat) (All : Nat → Prop)
    (sig : Nat → Option Nat) (y F : Nat) (l : List Nat) (u : Nat) : Prop :=
  (bodyOf' C' verts O All u = false → ∀ c0, mixMap C C' verts Oc O All sig u = some c0 →
      corrOf O (fun p => All p ∧ C'.jungle.Anc y p) c0 = true → C'.jungle.Anc y u) ∧
  Reg4 C C' verts Oc O All sig (C'.jungle.Anc y) (fun o => C'.jungle.Anc o y) F l u

include D hsig hsig0 hBk in
/-- **R5′ (insertion-side normalization).**  (1) A stale vertex lies in `T'(y)` (containment, from
D3'); hence the sweep of `T'(y)` visits it, and (2)-(5) of `reg_phase4` apply with repair region
`T'(y)`: the lift is exact (the post-state committed header, or a tail-owned `J'`-ancestor of `y`
when the chain leaves the region), non-stale vertices are untouched, no unclaimed vertex keeps a
pointer at a corrected stage, and a landing inside the region is value-unchanged. -/
theorem ins_phase4 (U : InsUpdate C C' x y)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (l : List Nat) (hl : ∀ v ∈ verts, C'.jungle.Anc y v → v ∈ l) {u : Nat} (uv : u ∈ verts) :
    Ins4 C C' verts Oc O All sig y F l u := by
  refine ⟨fun bf c0 e cc => ins_contain D All sig hsig hsig0 U uv bf e cc, ?_⟩
  exact reg_phase4 D All sig hsig hsig0 hBk hcov hB F hF (C'.jungle.Anc y)
    (fun o => C'.jungle.Anc o y)
    (fun o c0 up yc nr => by
      rcases anc_comparable C'.jungle up yc with a | a
      · exact a
      · exact absurd a nr)
    l uv (fun bf c0 e cc => hl u uv (ins_contain D All sig hsig hsig0 U uv bf e cc))

end

/-- **R5′ for the adopting tree-edge insertion** (`irred:thm:r5ins`): the Phase-4 normalization sweep
of `T'(y)` over the maintained map left by Phases 1–3 (candidate set `CandSetIns`, static targets
from a complete Phase-2 run). -/
theorem r5ins_adopt (D : P3Set C C' verts O Oc)
    (R : R1Ctx C C' (KK C verts Oc) Oc x y)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    {l0 : List Nat} {M0 : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l0 M0)
    (hl0 : ∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l0)
    (l : List Nat) (hl : ∀ v ∈ verts, C'.jungle.Anc y v → v ∈ l) {u : Nat} (uv : u ∈ verts) :
    Ins4 C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M0 y F l u := by
  have hB := candset_ins_hB R.upd (fun v p e => (R.hdrAnc v p e).1)
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have dr := detach_run hB acyc run
  refine ins_phase4 D (CandSetIns (KK C verts Oc) C'.jungle y) M0 ?_ ?_
    (candset_ins_hBk R.upd (fun v p e => (R.hdrAnc v p e).1)) R.upd
    (fun p pO np => not_bdiffers (candset_ins_covers verts D.edgeIn' D.parentIn' D.memOc D.sortc R p
      ((D.mem_eq p).mpr pO) np)) hB F hF l hl uv
  · intro u h1 lam au hk nl
    exact (dr.2 u (hl0 u au)).2 h1 lam hk nl
  · intro u hk
    by_cases ul : u ∈ l0
    · exact (dr.2 u ul).1 hk
    · rw [dr.1 u ul]; exact hk

end

end LNF.Irreducible
