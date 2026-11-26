module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.EvictionExact

public section

/-! The whole header map after Phase 4 (`irred:inline:complete_deletion`, tree-edge branch).

When the repair region of Phase 4 is everything (`R = True`), i.e. every candidate stage is rebuilt
by Phase 3 -- the candidate set of the tree-edge deletion (`CandSet`) already contains every
ancestor-or-self of `top` -- the header map left by Phase 4 is the post-state header map at every
vertex.  Claimed vertices carry the stage that claimed them, stale vertices are lifted to their
post-state header (`reg_phase4`), and every other vertex already carries it: an unclaimed vertex
whose entry is not a rebuilt stage keeps its pre-state header or its static target, and both are its
innermost surviving stage (`unclaimed_final`).  No dispatch tail is needed after the repair. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}
variable (D : P3Set C C' verts O Oc) (All : Nat → Prop) (sig : Nat → Option Nat)
  (hsig : ∀ u h1 lam, All u → (KK C verts Oc).hdr u = some h1 → NcaO C'.jungle lam u h1 →
    SigmaIs (KK C verts Oc) C'.jungle All lam h1 (sig u))
  (hsig0 : ∀ u, (KK C verts Oc).hdr u = none → sig u = none)

include D hsig hsig0 in
/-- **Unclaimed vertices.**  A vertex that no rebuilt stage claims and whose Phase-3 entry is not a
rebuilt stage already carries its post-state header: its pre-state header (a non-candidate) or, for
a candidate, its static target. -/
theorem unclaimed_final
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {u : Nat} (uv : u ∈ verts) (bf : bodyOf' C' verts O All u = false)
    (nc : ∀ c0, mixMap C C' verts Oc O All sig u = some c0 → corrOf O All c0 = false) :
    mixMap C C' verts Oc O All sig u = (KK C' verts O).hdr u := by
  classical
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have lamC' := laminarity C' verts D.edgeIn D.parentIn D.memO D.sort
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have uO : u ∈ O := (D.memO u).mpr uv
  have uOc : u ∈ Oc := (D.mem_eq u).mpr uO
  have inn := hdr_innermost C' verts D.edgeIn D.parentIn D.memO D.sort uO
  -- the post-state header of `u` is not a candidate: it would have claimed `u`
  have postNC : ∀ p, (KK C' verts O).hdr u = some p → ¬ All p := fun p hd ap => by
    have : bodyOf' C' verts O All u = true := bodyOf'_true.mpr ⟨p, hd, ap⟩
    rw [bf] at this; cases this
  -- hence it is value-unchanged and contained `u` pre-state
  have postPre : ∀ p, (KK C' verts O).hdr u = some p → Chain (KK C verts Oc) u p := by
    intro p hd
    have pO : p ∈ O := (lamC'.1 u p hd).2.2
    have lbp := (lb_same (hcov p pO (postNC p hd))).mpr (inn.2 p hd).2.1
    exact (D.chainPre ((D.mem_eq p).mpr pO) uOc).mpr lbp
  -- a non-candidate pre-state chain element above `u` still contains `u`
  have ncPost : ∀ z, Chain (KK C verts Oc) u z → z ≠ u → ¬ All z →
      z ∈ O ∧ LocalBody C'.edge (C'.jungle.Anc z) z u := by
    intro z cz zu nz
    have zOc : z ∈ Oc := chain_mem_O (fun v q e => (lamC.1 v q e).2.2) cz uOc
    have zO : z ∈ O := (D.mem_eq z).mp zOc
    exact ⟨zO, (lb_same (hcov z zO nz)).mp ((D.chainPre zOc uOc).mp cz)⟩
  -- with no pre-state header, `u` has no post-state header either
  have none_case : (KK C verts Oc).hdr u = none → (KK C' verts O).hdr u = none := by
    intro hk
    cases hd : (KK C' verts O).hdr u with
    | none => rfl
    | some p =>
      exfalso
      cases postPre p hd with
      | refl _ => exact (lamC'.1 _ _ hd).2.1 rfl
      | step e' _ => rw [hk] at e'; cases e'
  have mb := mix_base (C := C) (Oc := Oc) (sig := sig) bf
  rw [mb]
  unfold baseMap
  by_cases au : All u
  · rw [if_pos au]
    cases hk : (KK C verts Oc).hdr u with
    | none => rw [hsig0 u hk, none_case hk]
    | some h1 =>
      obtain ⟨lam, nl⟩ := nca_existsO C'.jungle u h1
      have hs := hsig u h1 lam au hk nl
      cases hd : (KK C' verts O).hdr u with
      | none =>
        cases hsg : sig u with
        | none => rfl
        | some t =>
          exfalso
          rw [hsg] at hs
          have cut : Chain (KK C verts Oc) u t := Chain.step hk hs.1.1
          have tu : t ≠ u := fun e => by
            subst e
            exact acyc t h1 hk hs.1.1
          obtain ⟨tO, lb⟩ := ncPost t cut tu (hs.2 t rfl).2
          exact (inn.1.mp hd) t tO ⟨fun e => tu e.symm, lb⟩
      | some p =>
        have np := postNC p hd
        have cp := postPre p hd
        have up : u ≠ p := fun e => (lamC'.1 u p hd).2.1 e.symm
        cases hsg : sig u with
        | none =>
          exfalso
          rw [hsg] at hs
          have all := sigma_first_none (K := KK C verts Oc) (J := C'.jungle) (All := All)
            hB hk nl hs
          cases cp with
          | refl _ => exact up rfl
          | step e' rest => rw [hk] at e'; cases e'; exact np (all p rest)
        | some t =>
          rw [hsg] at hs
          have tp : t = p := sigma_eq_p D All hB np cp up
            (fun z cz zp zne => by
              by_cases zu : z = u
              · rw [zu]; exact au
              · exact before_cand_fin D All hcov hd np cz zp zu zne)
            hk nl hs
          rw [tp]
  · rw [if_neg au]
    cases hk : (KK C verts Oc).hdr u with
    | none => rw [none_case hk]
    | some c0 =>
      have c0O : c0 ∈ O := (D.mem_eq c0).mp (lamC.1 u c0 hk).2.2
      have nc0 : ¬ All c0 := by
        have e : mixMap C C' verts Oc O All sig u = some c0 := by
          rw [mb]; unfold baseMap; rw [if_neg au]; exact hk
        have := nc c0 e
        unfold corrOf at this
        simpa [c0O] using this
      have c0u : c0 ≠ u := (lamC.1 u c0 hk).2.1
      obtain ⟨_, lb0⟩ := ncPost c0 (Chain.step hk (Chain.refl c0)) c0u nc0
      cases hd : (KK C' verts O).hdr u with
      | none => exact absurd ⟨fun e => c0u e.symm, lb0⟩ ((inn.1.mp hd) c0 c0O)
      | some p =>
        have pO : p ∈ O := (lamC'.1 u p hd).2.2
        -- post-state: `c0` contains `u`, so the chain from `u` to `c0` passes `p`
        have cpc0' : Chain (KK C' verts O) p c0 := by
          cases (D.chainPost c0O uO).mpr lb0 with
          | refl _ => exact absurd rfl c0u
          | step e' rest => rw [hd] at e'; cases e'; exact rest
        have cpc0 : Chain (KK C verts Oc) p c0 :=
          (D.chain_same (hcov c0 c0O nc0) ((D.memO c0).mp c0O) ((D.memO p).mp pO)).mpr cpc0'
        -- pre-state: `p` contains `u`, so the chain from `u` to `p` passes `c0`
        have cc0p : Chain (KK C verts Oc) c0 p := by
          cases postPre p hd with
          | refl _ => exact absurd rfl (lamC'.1 _ _ hd).2.1
          | step e' rest => rw [hk] at e'; cases e'; exact rest
        rw [chain_antisymm acyc cc0p cpc0]

include D hsig hsig0 in
/-- **The header map after Phase 4, region everywhere.**  At every vertex the lift of `reg_phase4`
with the repair region `R = True` leaves exactly the post-state header. -/
theorem final_hdr
    (hcov : ∀ p ∈ O, ¬ All p → ¬ BDiffers C C' p)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (F : Nat) (l : List Nat) {u : Nat} (uv : u ∈ verts)
    (hreg : Reg4 C C' verts Oc O All sig (fun _ => True) (fun _ => False) F l u) :
    regSweep C C' verts Oc O All sig (fun _ => True) F l u = (KK C' verts O).hdr u := by
  classical
  have ceq : corrOf O (fun p => All p ∧ True) = corrOf O All := by
    funext p; unfold corrOf; simp
  obtain ⟨h1, h2, _⟩ := hreg
  by_cases st : bodyOf' C' verts O All u = false ∧ ∃ c0, mixMap C C' verts Oc O All sig u = some c0 ∧
      corrOf O (fun p => All p ∧ True) c0 = true
  · obtain ⟨bf, c0, e, cc⟩ := st
    rcases (h1 bf c0 e cc).2.1 with h | ⟨o, _, _, nR, _⟩
    · exact h
    · exact absurd trivial nR
  · rw [h2 st]
    by_cases bt : bodyOf' C' verts O All u = true
    · obtain ⟨w, hd, aw⟩ := bodyOf'_true.mp bt
      rw [mix_claim (Oc := Oc) (sig := sig) hd aw]
      exact hd.symm
    · have bf : bodyOf' C' verts O All u = false := by simpa using bt
      refine unclaimed_final D All sig hsig hsig0 hcov hB uv bf (fun c0 e => ?_)
      refine Bool.eq_false_iff.mpr (fun cc => st ⟨bf, c0, e, ?_⟩)
      rw [ceq]; exact cc

end

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat} {top : Option Nat}

open Classical in
/-- **Tree-edge deletion: records and headers after the repair.**  With the candidate set
`CandSet` (which contains every ancestor-or-self of `top`), the dictionary left by Phases 2-3 is
the post-state record set, the Phase-4 sweep terminates, and the header map it leaves is the
post-state header map at every vertex: Phases 1-4 alone repair records and headers, with no
dispatch tail. -/
theorem tree_delete_hdr_rec (D : P3Set C C' verts O Oc)
    (Rc : DelCtx C C' (KK C verts Oc) Oc x y top)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M)
    (hl : ∀ v, delCand C C' verts Oc y top v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F)
    (clOf : List Nat → Nat → List Nat)
    (hcl : ∀ done h R', O = done ++ h :: R' → ∀ v, v ∈ clOf done h ↔
      v ≠ h ∧ p3Popped C C' verts Oc done (delCand C C' verts Oc y top) M h F F v)
    (n : Nat) (hn : 1 ≤ n) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0)
    (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    (∀ k ∈ verts, ∀ e f,
      (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0).ent k e f ↔
        Records C'.edge (C'.jungle.Anc k) k f e) ∧
    (coneSweep (sweepNb C' verts
        (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, [])).1 = [] ∧
    (∀ u ∈ verts, regSweep C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
      (delVisited C' verts top
        (delDict C C' verts O Oc (delCand C C' verts Oc y top) M clOf n F ms0) fuel wl0) u =
      (KK C' verts O).hdr u) := by
  have hcov : ∀ p ∈ O, ¬ delCand C C' verts Oc y top p → ¬ Differs C C' p :=
    fun p pO => candset_covers C C' verts D.edgeIn' D.parentIn' D.memOc D.sortc Rc p
      ((D.mem_eq p).mpr pO)
  have hB := candset_hB Rc
  have hBk := candset_hBk Rc
  have hcovB : ∀ p ∈ O, ¬ delCand C C' verts Oc y top p → ¬ BDiffers C C' p :=
    fun p pO np => not_bdiffers (hcov p pO np)
  obtain ⟨hsig, hsig0, _⟩ := delRun_hyps D _ hBk hcovB hB run hl F hF
  obtain ⟨ex, fin, P4, _⟩ := eviction_exact D Rc run hl F hF clOf hcl n hn ms0 h0
    (fun _ => True) (fun _ => False) (fun _ _ _ _ nR => absurd trivial nR)
    wl0 hseed hwl fuel hfuel
  exact ⟨ex, fin, fun u uv => final_hdr D _ M hsig hsig0 hcovB hB F _ uv (P4 u uv)⟩

end

end LNF.Irreducible
