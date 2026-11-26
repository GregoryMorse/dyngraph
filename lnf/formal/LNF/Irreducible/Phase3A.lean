module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase3Mix
import LNF.Irreducible.RebuildExact
import LNF.Irreducible.PrefixFacts

public section

/-! Clause A of the normalized climb on the deletion side (`irred:lem:normclimb` (i)-(ii)). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc done R' : List Nat} {h x y : Nat}

/-- A value-unchanged stage has the same body in both configurations. -/
theorem lb_same {p u : Nat} (nd : ¬ BDiffers C C' p) :
    LocalBody C.edge (C.jungle.Anc p) p u ↔ LocalBody C'.edge (C'.jungle.Anc p) p u := by
  have no1 : ¬ ∃ v, ¬ (LocalBody C.edge (C.jungle.Anc p) p v ↔
      LocalBody C'.edge (C'.jungle.Anc p) p v) := fun h1 => nd h1
  exact Classical.byContradiction fun nv => no1 ⟨u, nv⟩

/-- Every chain element strictly between `u` and the (non-candidate) post-state header `p` of `u` is
a candidate, and was processed before `p`'s successor stages. -/
theorem before_cand (D : P3Set C C' verts O Oc)
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (All : Nat → Prop)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) {u p z : Nat}
    (hd : (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some p)
    (np : ¬ All p)
    (cz : Chain (KK C verts Oc) u z) (zp : Chain (KK C verts Oc) z p) (zu : z ≠ u) (zpne : z ≠ p) :
    All z ∧ z ∈ done := by
  have fin := prefix_hdr_final c hd
  have uO : u ∈ O := (D.memO u).mpr (by
    exact (D.memO u).mp (collapse_hdr_mem (ofConfiguration_good C' verts D.edgeIn D.parentIn)
      D.memO D.sort fin.1))
  have uOc : u ∈ Oc := (D.mem_eq u).mpr uO
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  have zOc : z ∈ Oc := chain_mem_O (fun v q e => (lamC.1 v q e).2.2) cz uOc
  have zO : z ∈ O := (D.mem_eq z).mp zOc
  have pd : p ∈ done := fin.2
  have pO : p ∈ O := by rw [c.eq]; exact List.mem_append_left _ pd
  have l1 : C'.jungle.pre (some h) < C'.jungle.pre (some p) := c.done_pre p pd
  have nd := hcov p pO np
  have zp' : Chain (KK C' verts O) z p :=
    (D.chain_same nd ((D.memO p).mp pO) ((D.memO z).mp zO)).mp zp
  have l2 := (lamC'.2.1 z p zO zp').2 zpne
  have a2 : C'.jungle.Anc p z := (lamC'.2.1 z p zO zp').1
  have lt : C'.jungle.pre (some h) < C'.jungle.pre (some z) := Nat.lt_trans l1 l2.1
  have zd : z ∈ done := mem_done_of_pre_gt c zO lt
  refine ⟨?_, zd⟩
  refine Classical.byContradiction fun naz => ?_
  have nd' := hcov z zO naz
  have lbC := (D.chainPre zOc uOc).mp cz
  have lbC' := (lb_same nd').mp lbC
  obtain ⟨_, some_case⟩ := hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO
  have inner := (some_case p fin.1).2.2 z zO (fun e => zu e.symm) lbC'
  exact zpne (ancestor_antisymm' inner a2)

/-- The Phase-2 static target of a candidate on the chain below a non-candidate header `p` is
exactly `p`, given that every chain element strictly between the candidate and `p` is a
candidate. -/
theorem sigma_eq_p (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {p c0 h1 t : Nat} {lam : Option Nat} (np : ¬ All p)
    (cc : Chain (KK C verts Oc) c0 p) (c0p : c0 ≠ p)
    (inv : ∀ z, Chain (KK C verts Oc) c0 z → Chain (KK C verts Oc) z p → z ≠ p → All z)
    (e0 : (KK C verts Oc).hdr c0 = some h1) (nl : NcaO C'.jungle lam c0 h1)
    (hs : SigmaIs (KK C verts Oc) C'.jungle All lam h1 (some t)) : t = p := by
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have chp : Chain (KK C verts Oc) h1 p := by
    cases cc with
    | refl _ => exact absurd rfl c0p
    | step e' rest => rw [e0] at e'; cases e'; exact rest
  have first := sigma_first_some (K := KK C verts Oc) (J := C'.jungle) (All := All)
    hB acyc e0 nl hs
  obtain ⟨⟨ct, _⟩, _⟩ := hs
  have nt := first.2
  by_cases tp : t = p
  · exact tp
  exfalso
  rcases chain_lin ct chp with c1 | c1
  · exact nt (inv t (Chain.step e0 ct) c1 tp)
  · exact np (first.1 p chp c1 (fun e => tp e.symm))

theorem normLand_noncorr (M : Nat → Option Nat) (corr : Nat → Bool) {p : Nat}
    (np : corr p = false) : ∀ k, normLand M corr k (some p) = some p := by
  intro k
  cases k with
  | zero => rfl
  | succ k => simp [normLand, np]

section
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)
  (hBk : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k → All k)

include D hsig hsig0 in
/-- The normalization climb from a corrected stage `c0` of the pre-chain below the non-candidate
post-state header `p` of `u` lands exactly on `p`.  The invariant is that every chain element
strictly between `c0` and `p` is a candidate; it is transported along claiming jumps by the
(post-state) chain identity of the non-candidate stages. -/
theorem walk_to_p
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R')
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {p : Nat} (np : ¬ All p) (pO : p ∈ O) :
    ∀ k c0, prk C'.jungle verts c0 < k → corrOf done All c0 = true →
      Chain (KK C verts Oc) c0 p → c0 ≠ p →
      (∀ z, Chain (KK C verts Oc) c0 z → Chain (KK C verts Oc) z p → z ≠ p → All z) →
      normLand (mixMap C C' verts Oc done All sig) (corrOf done All) k (some c0) = some p := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have ncp : corrOf done All p = false := by
    unfold corrOf; simp [np]
  have nd := hcov p pO np
  intro k
  induction k with
  | zero => intro c0 lt; exact absurd lt (Nat.not_lt_zero _)
  | succ k ih =>
    intro c0 lt corr0 cp c0p inv
    have cc' : c0 ∈ done ∧ All c0 := by unfold corrOf at corr0; simpa using corr0
    have c0O : c0 ∈ O := by rw [c.eq]; exact List.mem_append_left _ cc'.1
    have c0v : c0 ∈ verts := (D.memO c0).mp c0O
    have pv : p ∈ verts := (D.memO p).mp pO
    by_cases bt : bodyOf' C' verts done All c0 = true
    · -- claimed by a rebuilt stage `w`
      obtain ⟨w, hdw, aw⟩ := bodyOf'_true.mp bt
      have fin := prefix_hdr_final c hdw
      have wO : w ∈ O := by rw [c.eq]; exact List.mem_append_left _ fin.2
      have wv : w ∈ verts := (D.memO w).mp wO
      have mw : mixMap C C' verts Oc done All sig c0 = some w := mix_claim (Oc := Oc) hdw aw
      have cp' : Chain (KK C' verts O) c0 p := (D.chain_same nd pv c0v).mp cp
      have wp' : Chain (KK C' verts O) w p := by
        cases cp' with
        | refl _ => exact absurd rfl c0p
        | step e' rest => rw [fin.1] at e'; cases e'; exact rest
      have wp : Chain (KK C verts Oc) w p := (D.chain_same nd pv wv).mpr wp'
      have wpne : w ≠ p := fun e => np (e ▸ aw)
      have corrw : corrOf done All w = true := by
        unfold corrOf; simp [aw, fin.2]
      have ltw : prk C'.jungle verts w < prk C'.jungle verts c0 := by
        obtain ⟨anc, ne⟩ := (prefix_stage c).2.hdrAnc c0 w hdw
        exact prk_lt C'.jungle verts wv
          (proper_ancestor_pre_lt' ((ofConfiguration_anc C' verts w c0).mp anc) ne)
      have step1 : normLand (mixMap C C' verts Oc done All sig) (corrOf done All) (k + 1) (some c0) =
          normLand (mixMap C C' verts Oc done All sig) (corrOf done All) k (some w) := by
        simp [normLand, corr0, mw]
      rw [step1]
      refine ih w (by omega) corrw wp wpne (fun z wz zp zne => ?_)
      -- a non-candidate `z` strictly between `w` and `p` would lie on `c0`'s chain as well
      refine Classical.byContradiction fun naz => ?_
      have zOc : z ∈ Oc := chain_mem_O (fun v q e => (lamC.1 v q e).2.2) wz
        ((D.mem_eq w).mpr wO)
      have zO : z ∈ O := (D.mem_eq z).mp zOc
      have zv : z ∈ verts := (D.memO z).mp zO
      have ndz := hcov z zO naz
      have wz' : Chain (KK C' verts O) w z := (D.chain_same ndz zv wv).mp wz
      have c0z' : Chain (KK C' verts O) c0 z := (Chain.step fin.1 (Chain.refl w)).trans wz'
      exact naz (inv z ((D.chain_same ndz zv c0v).mpr c0z') zp zne)
    · -- unclaimed: the entry is the static target, which is `p`
      have bf : bodyOf' C' verts done All c0 = false := by simpa using bt
      have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
      unfold baseMap at mb
      rw [if_pos cc'.2] at mb
      cases e0 : (KK C verts Oc).hdr c0 with
      | none =>
        exfalso
        cases cp with
        | refl _ => exact c0p rfl
        | step e' _ => rw [e0] at e'; cases e'
      | some h1 =>
        obtain ⟨lam, nl⟩ := nca_existsO C'.jungle c0 h1
        have hs := hsig c0 h1 lam cc'.2 e0 nl
        have hp : Chain (KK C verts Oc) h1 p := by
          cases cp with
          | refl _ => exact absurd rfl c0p
          | step e' rest => rw [e0] at e'; cases e'; exact rest
        cases hsg : sig c0 with
        | none =>
          exfalso
          rw [hsg] at hs
          have := sigma_first_none (K := KK C verts Oc) (J := C'.jungle) (All := All) hB e0 nl hs
          exact np (this p hp)
        | some t =>
          rw [hsg] at hs
          have tp := sigma_eq_p D All hB np cp c0p inv e0 nl hs
          have mp : mixMap C C' verts Oc done All sig c0 = some p := by rw [mb, hsg, tp]
          have step1 : normLand (mixMap C C' verts Oc done All sig) (corrOf done All) (k + 1)
              (some c0) = normLand (mixMap C C' verts Oc done All sig) (corrOf done All) k (some p) := by
            simp [normLand, corr0, mp]
          rw [step1]
          exact normLand_noncorr _ _ ncp k

include D hsig hsig0 in
/-- **Clause A (deletion side).**  Inside `T(h)` every finished-stage header is visible to the
normalized climb: directly, or by reading through the corrected stages that have lost the vertex. -/
theorem clause_A_del
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q) :
    ∀ u p, (Flow.ofConfiguration C' verts).anc h u = true →
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init).hdr u = some p →
      (mixMap C C' verts Oc done All sig u = some p ∧
        (corrOf done All p = true → bodyOf' C' verts done All u = true)) ∨
      (∃ p0, mixMap C C' verts Oc done All sig u = some p0 ∧
        (Flow.ofConfiguration C' verts).anc p0 h = false ∧ corrOf done All p0 = true ∧
        bodyOf' C' verts done All u = false ∧
        normLand (mixMap C C' verts Oc done All sig) (corrOf done All) F (some p0) = some p ∧
        p ≠ h ∧ (Flow.ofConfiguration C' verts).anc h p = true) := by
  classical
  intro u p au hd
  have fin := prefix_hdr_final c hd
  have pd : p ∈ done := fin.2
  by_cases ap : All p
  · left
    exact ⟨mix_claim (Oc := Oc) hd ap, fun _ => bodyOf'_true.mpr ⟨p, hd, ap⟩⟩
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have ncp : corrOf done All p = false := by unfold corrOf; simp [ap]
  have bf : bodyOf' C' verts done All u = false := by
    refine Bool.eq_false_iff.mpr (fun bt => ?_)
    obtain ⟨w, hdw, aw⟩ := bodyOf'_true.mp bt
    rw [hd] at hdw; cases hdw; exact ap aw
  have uO : u ∈ O := (D.memO u).mpr ((D.memO u).mp (collapse_hdr_mem
    (ofConfiguration_good C' verts D.edgeIn D.parentIn) D.memO D.sort fin.1))
  have pO : p ∈ O := by rw [c.eq]; exact List.mem_append_left _ pd
  obtain ⟨_, some_case⟩ := hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO
  obtain ⟨upne, lbp', _⟩ := some_case p fin.1
  have lbp := (lb_same (hcov p pO ap)).mpr lbp'
  have cp : Chain (KK C verts Oc) u p :=
    (D.chainPre ((D.mem_eq p).mpr pO) ((D.mem_eq u).mpr uO)).mpr lbp
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have l1 : C'.jungle.pre (some h) < C'.jungle.pre (some p) := c.done_pre p pd
  have ph : p ≠ h := fun e => by subst e; exact Nat.lt_irrefl _ l1
  have hp : (Flow.ofConfiguration C' verts).anc h p = true := by
    have a1 : C'.jungle.Anc p u := (ofConfiguration_anc C' verts p u).mp
      ((prefix_stage c).2.hdrAnc u p hd).1
    have a2 : C'.jungle.Anc h u := (ofConfiguration_anc C' verts h u).mp au
    rcases anc_comparable C'.jungle a1 a2 with a | a
    · exfalso
      exact Nat.not_lt.mpr (anc_pre_le C'.jungle a) l1
    · exact (ofConfiguration_anc C' verts h p).mpr a
  have uneq : u ≠ p := upne
  by_cases au' : All u
  · -- the entry is the static target, which is `p`
    left
    refine ⟨?_, fun hc => absurd hc (by simp [ncp])⟩
    have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
    unfold baseMap at mb
    rw [if_pos au'] at mb
    cases e0 : (KK C verts Oc).hdr u with
    | none =>
      exfalso
      cases cp with
      | refl _ => exact uneq rfl
      | step e' _ => rw [e0] at e'; cases e'
    | some h1 =>
      obtain ⟨lam, nl⟩ := nca_existsO C'.jungle u h1
      have hs := hsig u h1 lam au' e0 nl
      have hpc : Chain (KK C verts Oc) h1 p := by
        cases cp with
        | refl _ => exact absurd rfl uneq
        | step e' rest => rw [e0] at e'; cases e'; exact rest
      cases hsg : sig u with
      | none =>
        exfalso
        rw [hsg] at hs
        exact ap (sigma_first_none (K := KK C verts Oc) (J := C'.jungle) (All := All) hB e0 nl hs p hpc)
      | some t =>
        rw [hsg] at hs
        have inv : ∀ z, Chain (KK C verts Oc) u z → Chain (KK C verts Oc) z p → z ≠ p → All z := by
          intro z cz zp zne
          by_cases zu : z = u
          · rw [zu]; exact au'
          · exact (before_cand D c All hcov hd ap cz zp zu zne).1
        have tp := sigma_eq_p D All hB ap cp uneq inv e0 nl hs
        rw [mb, hsg, tp]
  · -- the entry is the pre-state header
    have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
    unfold baseMap at mb
    rw [if_neg au'] at mb
    cases cp with
    | refl _ => exact absurd rfl uneq
    | @step _ p1 _ e' rest =>
      by_cases p1p : p1 = p
      · left
        subst p1p
        exact ⟨by rw [mb, e'], fun hc => absurd hc (by simp [ncp])⟩
      · right
        have p1u : p1 ≠ u := (lamC.1 u p1 e').2.1
        have bc := before_cand D c All hcov hd ap (Chain.step e' (Chain.refl p1)) rest p1u p1p
        have corr1 : corrOf done All p1 = true := by
          unfold corrOf; simp [bc.1, bc.2]
        have p1O : p1 ∈ O := by rw [c.eq]; exact List.mem_append_left _ bc.2
        have lt1 : C'.jungle.pre (some h) < C'.jungle.pre (some p1) := c.done_pre p1 bc.2
        refine ⟨p1, by rw [mb, e'], ?_, corr1, bf, ?_, ph, hp⟩
        · refine Bool.eq_false_iff.mpr (fun a => ?_)
          exact Nat.not_lt.mpr (anc_pre_le C'.jungle ((ofConfiguration_anc C' verts p1 h).mp a)) lt1
        · refine walk_to_p D All sig hsig hsig0 c hcov hB ap pO F p1
            (Nat.lt_of_lt_of_le (hn p1 ((D.memO p1).mp p1O)) hF) corr1 rest p1p ?_
          intro z c1 c2 zne
          have zu : z ≠ u := fun e =>
            p1u (chain_antisymm acyc (e ▸ c1) (Chain.step e' (Chain.refl p1)))
          exact (before_cand D c All hcov hd ap (Chain.step e' c1) c2 zu zne).1

include D hsig hsig0 hBk in
/-- **Normalized partial climb, deletion side (`irred:lem:normclimb`).**  At the start of any
stage `h` of the post-state construction, with the candidate stages already processed having
written the construction's claims, `findLoopHeadPartial` over the maintained map agrees with the
construction's representative map.  Hypotheses: Phase-2 static targets (`hsig`), coverage of
changed stages (`hcov`), the Phase-1 broken-link collection (`hB`) and fuel. -/
theorem normclimb_del_hyps
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q) :
    PartialHyps (Flow.ofConfiguration C' verts) done h (mixMap C C' verts Oc done All sig)
      (corrOf done All) (bodyOf' C' verts done All) F :=
  mix_hyps D All sig hsig hsig0 hBk c F n hn hF hcov
    (clause_A_del D All sig hsig hsig0 c F n hn hF hcov hB)

include D hsig hsig0 hBk in
/-- **Normalized partial climb, deletion side (`irred:lem:normclimb`)**: the climb agrees with the
construction's representative map. -/
theorem normclimb_del
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q) :
    LiftAgrees (Flow.ofConfiguration C' verts)
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
      (flhP (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All sig)
        (corrOf done All) (bodyOf' C' verts done All) h F n) :=
  liftAgrees_of_hyps c (normclimb_del_hyps D All sig hsig hsig0 hBk c F n hn hF hcov hB) n hn

include D hBk in
/-- The mixed-state invariant of the maintained map, with the Phase-2 map from the detach run. -/
theorem normclimb_del_run_hyps
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M)
    (hl : ∀ v, All v → v ∈ l) :
    PartialHyps (Flow.ofConfiguration C' verts) done h (mixMap C C' verts Oc done All M)
      (corrOf done All) (bodyOf' C' verts done All) F := by
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have dr := detach_run hB acyc run
  refine normclimb_del_hyps D All M ?_ ?_ hBk c F n hn hF hcov hB
  · intro u h1 lam au hk nl
    exact (dr.2 u (hl u au)).2 h1 lam hk nl
  · intro u hk
    by_cases ul : u ∈ l
    · exact (dr.2 u ul).1 hk
    · rw [dr.1 u ul]; exact hk

include D hBk in
/-- **Normalized partial climb on the deletion side, with the Phase-2 map from the detach run.**
`M` is the map left by a complete Phase-2 run over the candidate list `l` (every candidate is on
the list); it supplies the static targets. -/
theorem normclimb_del_run
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M)
    (hl : ∀ v, All v → v ∈ l) :
    LiftAgrees (Flow.ofConfiguration C' verts)
      (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
      (flhP (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All M)
        (corrOf done All) (bodyOf' C' verts done All) h F n) :=
  liftAgrees_of_hyps c (normclimb_del_run_hyps D All hBk c F n hn hF hcov hB run hl) n hn

include D hBk in
/-- **R4, stage exactness (deletion side, non-tree edge).**  At a candidate stage `h`, the Phase-3
worklist closure -- seeded with the stage's seeds and lifting by the normalized partial climb over
the maintained map -- is exactly the construction's body representatives, and its non-stage
members receive final header `h`. -/
theorem r4_stage_del
    (c : Ctx (Flow.ofConfiguration C' verts) O done h R') (F n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (hF : n ≤ F)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M)
    (hl : ∀ v, All v → v ∈ l) (r : Nat) :
    (Lfp (seeds (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
      (levelEmit (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
        (flhP (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All M)
          (corrOf done All) (bodyOf' C' verts done All) h F n)) r ↔
      Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b r)) ∧
    (r ≠ h → Lfp (seeds (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h)
      (levelEmit (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h
        (flhP (Flow.ofConfiguration C' verts).anc (mixMap C C' verts Oc done All M)
          (corrOf done All) (bodyOf' C' verts done All) h F n)) r →
      (collapse (Flow.ofConfiguration C' verts) O).hdr r = some h) := by
  have L := normclimb_del_run D All hBk c F n hn hF hcov hB run hl
  exact ⟨rebuild_exact c L r, fun rh lf => rebuild_hdr c L rh lf⟩

end

end

end LNF.Irreducible
