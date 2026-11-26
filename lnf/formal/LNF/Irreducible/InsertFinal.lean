module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.FinalTypes

public section

/-! The whole state after the adopting tree-edge insertion repair
(`irred:inline:complete_insertion`, tree-edge branch).

The insertion candidate set `CandSetIns` already contains `y` and every `J'`-ancestor of `y`, the
stages the dispatch tail would rebuild.  With it, every stale vertex of the Phase-4 sweep lies in
`T'(y)` even when every candidate counts as corrected (`ins_contain_all`), so the sweep of `T'(y)`
lifts every stale vertex to its post-state header.  Together with the generic record and type
theorems of the deletion side, Phases 1-4 leave records, types and headers exact: no dispatch tail
runs after an adopting insertion either. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)

include D hsig hsig0 in
/-- **Containment, region everywhere.**  A stale vertex (unclaimed, entry a rebuilt stage) lies in
`T'(y)`, whatever rebuilt stage it points at.  An entry outside `T'(y)` is a pre-state header `c0`
whose body keeps `u` (`c0` is a `J'`-ancestor of `y`, so `T(c0) ⊆ T'(c0)`, or `c0` is unrelated to
`y` and unchanged); the post-state header of `u` is then a value-unchanged stage below `c0` that
contained `u` before the update, hence equal to `c0`, which is rebuilt and would have claimed `u`. -/
theorem ins_contain_all (U : InsUpdate C C' x y)
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p) {u c0 : Nat} (uv : u ∈ verts)
    (bf : bodyOf' C' verts O All u = false)
    (e : mixMap C C' verts Oc O All sig u = some c0)
    (cc : corrOf O All c0 = true) : C'.jungle.Anc y u := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  have cc' : c0 ∈ O ∧ All c0 := by unfold corrOf at cc; simpa using cc
  have mb' := mix_base (C := C) (Oc := Oc) (sig := sig) bf
  unfold baseMap at mb'
  by_cases au : All u
  · exfalso
    have corrU : corrOf O All u = true := by unfold corrOf; simp [(D.memO u).mpr uv, au]
    exact mix_hsigma D All sig hsig hsig0 (done := O) corrU bf e cc'.2
  rw [if_neg au] at mb'
  have hk : (KK C verts Oc).hdr u = some c0 := by rw [← mb']; exact e
  refine Classical.byContradiction fun nyu => ?_
  have uO : u ∈ O := (D.memO u).mpr uv
  have uOc : u ∈ Oc := (D.mem_eq u).mpr uO
  have c0O : c0 ∈ O := cc'.1
  have c0Oc : c0 ∈ Oc := (D.mem_eq c0).mpr c0O
  have c0u : c0 ≠ u := (lamC.1 u c0 hk).2.1
  have jc' : C'.jungle.Anc c0 u := (U.scancomp nyu c0).mpr (lamC.1 u c0 hk).1
  have nyc : ¬ C'.jungle.Anc y c0 := fun yc => nyu (ancestor_trans' yc jc')
  -- `c0` still contains `u` after the update
  have lbPre : LocalBody C.edge (C.jungle.Anc c0) c0 u :=
    (D.chainPre c0Oc uOc).mp (Chain.step hk (Chain.refl c0))
  have lbPost : LocalBody C'.edge (C'.jungle.Anc c0) c0 u := by
    by_cases cy : C'.jungle.Anc c0 y
    · refine Classical.byContradiction fun nlb => ?_
      obtain ⟨v', lb', _, nv'⟩ := U.shrink lbPre nlb
      exact nv' (ancestor_trans' cy (U.leaver_scanned lb'.1 nv'))
    · exact ((U.stage_unchanged c0 nyc cy).2.1 u).mpr lbPre
  have inn := hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO
  cases hd : (KK C' verts O).hdr u with
  | none => exact (inn.1.mp hd) c0 c0O ⟨fun e => c0u e.symm, lbPost⟩
  | some p =>
    have pO : p ∈ O := (lamC'.1 u p hd).2.2
    -- the post-state header of `u` is not rebuilt: it would have claimed `u`
    have np : ¬ All p := fun ap => by
      have : bodyOf' C' verts O All u = true := bodyOf'_true.mpr ⟨p, hd, ap⟩
      rw [bf] at this; cases this
    -- post-state: the chain from `u` to `c0` passes `p`
    have cpc0' : Chain (KK C' verts O) p c0 := by
      cases (D.chainPost c0O uO).mpr lbPost with
      | refl _ => exact absurd rfl c0u
      | step e' rest => rw [hd] at e'; cases e'; exact rest
    -- pre-state: `p` (value-unchanged) contained `u`, so the chain from `u` to `p` passes `c0`
    have lbp' := (inn.2 p hd).2.1
    have lbp := (lb_same (hcov p pO np)).mpr lbp'
    have cup : Chain (KK C verts Oc) u p := (D.chainPre ((D.mem_eq p).mpr pO) uOc).mpr lbp
    have cc0p : Chain (KK C verts Oc) c0 p := by
      cases cup with
      | refl _ => exact absurd rfl (lamC'.1 _ _ hd).2.1
      | step e' rest => rw [hk] at e'; cases e'; exact rest
    have pc0 : C.jungle.Anc p c0 := chain_up (fun v q e => (lamC.1 v q e).1) cc0p
    have c0p' : C'.jungle.Anc c0 p := chain_up (fun v q e => (lamC'.1 v q e).1) cpc0'
    have nyp : ¬ C'.jungle.Anc y p := fun yp => nyu (ancestor_trans' yp lbp'.1)
    have c0p : C.jungle.Anc c0 p := (U.scancomp nyp c0).mp c0p'
    rw [← ancestor_antisymm' c0p pc0] at np
    exact np cc'.2

end

/-- An adopting tree-edge insertion never adds a self-loop. -/
theorem InsUpdate.self_same {C C' : NConf Nat} {x y : Nat} (U : InsUpdate C C' x y) (k : Nat) :
    C.edge k k ↔ C'.edge k k := by
  rw [U.edge' k k]
  unfold insertEdge
  refine ⟨Or.inl, fun h => h.elim id ?_⟩
  rintro ⟨rfl, rfl⟩
  have s := C'.jungle.parent_strict k
  rw [U.adopt] at s
  omega

/-! ### Adopting tree-edge insertion: the whole state -/

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- **Adopting tree-edge insertion repairs the whole state.**  With Phase 1's candidate set
`CandSetIns` (the collection over `T'(y)` together with `y` and its `J'`-ancestors), a complete
Phase-2 detach run, Phase 3 popping the worklist closure of each candidate in any order, and the
Phase-4 sweep over a list containing `T'(y)`: starting from the exact pre-state (records and
types),

1. every record dictionary is the post-state record set,
2. every loop type is the post-state type, and
3. every header is the post-state header.

So Phases 1-4 alone produce the exact post-state: no dispatch tail runs after the repair. -/
theorem tree_insert_exact (D : P3Set C C' verts O Oc)
    (R : R1Ctx C C' (KK C verts Oc) Oc x y)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M)
    (hl : ∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ p3Popped C C' verts Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M h F F v)
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts Oc).typ k)
    (lw : List Nat) (hlw : ∀ v ∈ verts, C'.jungle.Anc y v → v ∈ lw) :
    (∀ k ∈ verts, ∀ e f,
      (delState C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M clOf n F ms0).ent k e f ↔
        Records C'.edge (C'.jungle.Anc k) k f e) ∧
    (∀ k ∈ verts,
      (delState C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M clOf n F ms0).typ k =
        (KK C' verts O).typ k) ∧
    (∀ u ∈ verts, regSweep C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M
      (fun _ => True) F lw u = (KK C' verts O).hdr u) := by
  classical
  have hcov : ∀ p ∈ O, ¬ CandSetIns (KK C verts Oc) C'.jungle y p → ¬ Differs C C' p :=
    fun p pO => candset_ins_covers verts D.edgeIn' D.parentIn' D.memOc D.sortc R p
      ((D.mem_eq p).mpr pO)
  have hB := candset_ins_hB R.upd (fun v p e => (R.hdrAnc v p e).1)
  have hBk := candset_ins_hBk R.upd (fun v p e => (R.hdrAnc v p e).1)
  have hcovB : ∀ p ∈ O, ¬ CandSetIns (KK C verts Oc) C'.jungle y p → ¬ BDiffers C C' p :=
    fun p pO np => not_bdiffers (hcov p pO np)
  obtain ⟨hsig, hsig0, hlf⟩ := delRun_hyps D _ hBk hcovB hB run hl F hF
  have hcl' : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ Fact (Flow.ofConfiguration C' verts)
        (done.foldl (step (Flow.ofConfiguration C' verts)) CState.init) h (.b v) := by
    intro done h R' eq v
    have c : Ctx (Flow.ofConfiguration C' verts) O done h R' :=
      ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
    have S := r4_full_ins_adopt D R c F F hF (Nat.le_refl F) run hl
    exact (hcl done h R' eq v).trans (and_congr_right fun _ => S.1 v)
  have ex := del_records_exact D _ M hsig hsig0 hcov
    (fun done h => p3Lift C C' verts Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M h F F) hlf
    clOf hcl' n hn (p2Typ (Flow.ofConfiguration C' verts) (CandSetIns (KK C verts Oc) C'.jungle y) ms0)
    h0
  refine ⟨ex, del_typ_exact D _ M hsig hsig0 hcov _ hlf clOf hcl' n hn ms0 h0 ht0
    (fun k _ => R.upd.self_same k), fun u uv => ?_⟩
  have ceq : corrOf O (fun p => CandSetIns (KK C verts Oc) C'.jungle y p ∧ True) =
      corrOf O (CandSetIns (KK C verts Oc) C'.jungle y) := by
    funext p; unfold corrOf; simp
  refine final_hdr D _ M hsig hsig0 hcovB hB F lw uv ?_
  refine reg_phase4 D _ M hsig hsig0 hBk hcovB hB F hF (fun _ => True) (fun _ => False)
    (fun _ _ _ _ nR => absurd trivial nR) lw uv (fun bf c0 e cc => hlw u uv ?_)
  rw [ceq] at cc
  exact ins_contain_all D _ M hsig hsig0 R.upd hcovB uv bf e cc

end

end LNF.Irreducible
