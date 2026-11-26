module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.LevelCfg
public import LNF.Irreducible.Collectors
import LNF.Irreducible.PrefixFacts

public section

/-! One level of the insertion dispatch commits exactly the next maintained header map.

At an affected stage `g` (it contains `x`, and its body contains `y`) with the maintained map
`Mf done`, the worklist closure seeded at the representative of `x` pops exactly the new
representatives of `g`'s body (and possibly old ones, which already point at `g`); assigning
`g` to the popped vertices yields `Mf (done ++ [g])`. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

theorem InsSet.aff_ne (S : InsSet C C' verts O x y) {g : Nat} (ag : Aff C x y g) : x ≠ g := by
  intro e
  subst e
  exact S.notAnc ag.2.1

theorem level_exact (S : InsSet C C' verts O x y) {done R' : List Nat} {g : Nat}
    (eq : O = done ++ g :: R') (ag : Aff C x y g) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    let G' := FlowOf C' verts
    let st := done.foldl (step G') CState.init
    let lf := flh G'.anc (Mf C C' verts O done) g n
    ∀ u, (Lfp [lf x] (levelEmit G' st g lf) u → Mf C C' verts O (done ++ [g]) u = some g) ∧
      (¬ Lfp [lf x] (levelEmit G' st g lf) u →
        Mf C C' verts O (done ++ [g]) u = Mf C C' verts O done u) := by
  intro G' st lf
  have c : Ctx G' O done g R' := S.ctx' eq
  obtain ⟨S0, HS⟩ := prefix_stage c
  have hn' : ∀ w ∈ G'.verts, G'.rk w < n := hn
  have L : LiftAgrees G' st g lf :=
    liftAgrees_of_mixed c (Mf C C' verts O done) n hn' (fun u p _ e => mf_hA S c u p e) (mf_hB S c)
      (fun u p e => mf_hC S done u p e)
  have xg : x ≠ g := S.aff_ne ag
  have ax : G'.anc g x = true := by
    rw [ofConfiguration_anc, S.anc']; exact ag.1
  have entV : ∀ gg p, p ∈ st.ent gg → p.1 ∈ G'.verts := fun gg p m => (S0.ent gg p.1 p.2 m).2.2.1
  -- the seed
  obtain ⟨lfx, _, _⟩ := emit_cond c S0 L S.xv ax xg
  have lbx : LocalBody C'.edge (C'.jungle.Anc g) g x := by
    have lby' := S.lb_mono ag.2
    have px : C'.jungle.Anc g x := by rw [S.anc']; exact ag.1
    exact ⟨px, reach_trans (Reach.tail Reach.refl ⟨px, lby'.1, (S.edge' x y).mpr (Or.inr ⟨rfl, rfl⟩)⟩) lby'.2⟩
  have bodyId := body_identity_configuration C' verts S.edgeIn' S.parentIn' S.memO S.sort' eq
  have seedF : Fact G' st g (.b (st.rho x)) :=
    fact_of_body c S0 S.xv ax xg ((bodyId x ((S.memO x).mpr S.xv)).mpr lbx)
  have seeds : ∀ s ∈ [lf x], Fact G' st g (.b s) := by
    intro s hs
    rw [List.mem_singleton] at hs
    rw [hs, lfx]; exact seedF
  have sound : ∀ r, Lfp [lf x] (levelEmit G' st g lf) r → Fact G' st g (.b r) :=
    fun r l => level_sound L entV seeds l
  intro u
  constructor
  · intro l
    have f := sound u l
    have rne : u ≠ g := by
      have ok := fact_ok c S0 f
      intro e
      have : u ∈ done := ok.2.1
      exact c.done_not this (by rw [e]; simp)
    have fin := fact_hdr_final c f rne
    exact mf_done fin (by simp)
  · intro nl
    have gO : g ∈ O := by rw [eq]; simp
    have gnd : g ∉ done := fun d => c.done_not d (by simp)
    cases hk : (KK C' verts O).hdr u with
    | none =>
      rw [mf_notdone (fun p e => by rw [hk] at e; cases e),
        mf_notdone (fun p e => by rw [hk] at e; cases e)]
    | some p =>
      have uO : u ∈ O := collapse_hdr_mem (ofConfiguration_good C' verts S.edgeIn' S.parentIn')
        S.memO S.sort' hk
      by_cases pg : p = g
      · subst pg
        rw [mf_done hk (by simp), mf_notdone (fun q e => by rw [hk] at e; cases e; exact gnd)]
        by_cases lb : LocalBody C.edge (C.jungle.Anc p) p u
        · exact (S.hdr_of_old uO hk lb).symm
        · exfalso
          apply nl
          have ch' := ((S.chainId' uO).2.2.1 p hk).1
          have lb' := (S.chainK' gO uO).mp ch'
          have ug : u ≠ p := fun e => (S.lam'.1 u p hk).2.1 e.symm
          have r := S.path_old ag lb' lb
          have hdn : st.hdr u = none := by
            cases hq : st.hdr u with
            | none => rfl
            | some q =>
              exfalso
              obtain ⟨e1, qd⟩ := prefix_hdr_final c hq
              have : q = p := Option.some.inj (e1.symm.trans hk)
              exact gnd (this ▸ qd)
          have rhou : st.rho u = u := (HS.hdr0 u uO).mp hdn
          have r' : Reach (fun a b => G'.edge a b = true ∧ a ∈ G'.verts ∧ b ∈ G'.verts ∧
              G'.anc p a = true ∧ G'.anc p b = true ∧ a ≠ p ∧ b ≠ p) u x :=
            reach_mono (fun a b h => by
              obtain ⟨hab, ha, hb, hap, hbp⟩ := h
              obtain ⟨av, bv⟩ := S.edgeIn a b hab
              exact ⟨(ofConfiguration_edge C' verts a b).mpr ((S.edge' a b).mpr (Or.inl hab)),
                av, bv, (ofConfiguration_anc C' verts p a).mpr (by rw [S.anc']; exact ha),
                (ofConfiguration_anc C' verts p b).mpr (by rw [S.anc']; exact hb), hap, hbp⟩) r
          have seedL : Lfp [lf x] (levelEmit G' st p lf) (st.rho x) := by
            rw [← lfx]; exact Lfp.seed (by simp)
          have := level_back c S0 L r' seedL
          rwa [rhou] at this
      · by_cases pd : p ∈ done
        · rw [mf_done hk pd, mf_done hk (by simp [pd])]
        · rw [mf_notdone (fun q e => by rw [hk] at e; cases e; simp [pd, pg]),
            mf_notdone (fun q e => by rw [hk] at e; cases e; exact pd)]

/-- **The real `loopPreds` seed list changes nothing: `alg:inc-driver`'s gap (1), closed.**
Every element `loopPreds` collects at the real dispatch is already inside the single-seed closure
`level_exact` characterizes, so seeding with the former instead of `[lf x]` gives the identical
closure (`Lfp.seeds_redundant`). The representative case (`lf x = x`) is exactly
`loopPreds_eq_levelEmit`; the non-representative case assembles the interior fact
(`Stage.rho_interior_eq`) and the external fact (`Stage.comp`, directly: an external real
predecessor of a settled representative's own member is recorded there) via the lifted/raw
ancestor bridge (`LiftAgrees.anc_iff`). -/
theorem loopPreds_within_level_closure (S : InsSet C C' verts O x y) {done R' : List Nat} {g : Nat}
    (eq : O = done ++ g :: R') (ag : Aff C x y g) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    let G' := FlowOf C' verts
    let st := done.foldl (step G') CState.init
    let lf := flh G'.anc (Mf C C' verts O done) g n
    ∀ z, z ∈ loopPreds (CollEnv.ofState G' st lf) x g → Lfp [lf x] (levelEmit G' st g lf) z := by
  intro G' st lf
  have c : Ctx G' O done g R' := S.ctx' eq
  obtain ⟨S0, HS⟩ := prefix_stage c
  have hn' : ∀ w ∈ G'.verts, G'.rk w < n := hn
  have L : LiftAgrees G' st g lf :=
    liftAgrees_of_mixed c (Mf C C' verts O done) n hn' (fun u p _ e => mf_hA S c u p e) (mf_hB S c)
      (fun u p e => mf_hC S done u p e)
  have xg : x ≠ g := S.aff_ne ag
  have ax : G'.anc g x = true := by
    rw [ofConfiguration_anc, S.anc']; exact ag.1
  obtain ⟨lfx, _, _⟩ := emit_cond c S0 L S.xv ax xg
  have hlf : ∀ w, w ∈ G'.verts → G'.anc (lf w) w = true :=
    fun w _ => flh_anc_self G'.anc g (Mf C C' verts O done) (anc_refl G')
      (fun _ _ _ hab hbc => anc_trans hab hbc) (mf_hC S done) n w
  have hent : ∀ gg w u, (w, u) ∈ st.ent gg → G'.anc gg w = false ∧ w ∈ G'.verts :=
    fun gg w u m => ⟨(S0.ent gg w u m).2.1, (S0.ent gg w u m).2.2.1⟩
  have xO : x ∈ O := (S.memO x).mpr S.xv
  by_cases hrep : lf x = x
  · intro z mem
    rw [loopPreds_eq_levelEmit L x S.xv hrep hlf hent] at mem
    rcases mem with heq | hz
    · rw [heq]; exact Lfp.seed (by rw [List.mem_singleton]; exact hrep.symm)
    · refine Lfp.next (Lfp.seed (List.mem_singleton_self (lf x))) ?_
      rwa [hrep]
  · have rfact := c.rep_facts S0 S.xv ax xg
    have lfxdone : lf x ∈ done := by rw [lfx]; exact rfact.1
    have fO : lf x ∈ O := by rw [c.eq]; exact List.mem_append_left _ lfxdone
    have fR : lf x ∉ g :: R' := fun mem => c.done_not lfxdone mem
    have ffix : st.rho (lf x) = lf x := by rw [lfx]; exact rfact.2.1
    have xrho : st.rho x = lf x := lfx.symm
    intro z mem
    rw [loopPreds_ofState_mem] at mem
    rcases mem with rfl | ⟨w, hw1, hw2, hw3, hw4, hw5, hw6⟩ | ⟨p, hp, h1, h2, h3, h4, h5⟩
    · exact Lfp.seed (by simp)
    · by_cases hint : G'.anc (lf x) w = true
      · have hwO : w ∈ O := (S.memO w).mpr hw1.1
        have rhow : st.rho w = lf x := S0.rho_interior_eq fO fR ffix xO xrho hwO hint hw1.2
        have ancGrhoW : G'.anc g (st.rho w) = true := by rw [rhow, lfx]; exact rfact.2.2
        have lfwEq : lf w = st.rho w := (L w hw1.1).2.1 ancGrhoW
        subst hw6
        rw [lfwEq, rhow]
        exact Lfp.seed (by simp)
      · have extRaw : G'.anc (lf x) w = false := by
          cases hb : G'.anc (lf x) w with
          | false => rfl
          | true => exact absurd hb hint
        have mem2 : (w, x) ∈ st.ent (lf x) :=
          S0.comp (lf x) fO fR ffix x xO xrho (Ne.symm hrep) w hw1.2 extRaw
        refine Lfp.next (Lfp.seed (List.mem_singleton_self _)) ?_
        show z ∈ levelEmit G' st g lf (lf x)
        unfold levelEmit
        rw [List.mem_append]
        refine Or.inr ?_
        rw [List.mem_filterMap]
        refine ⟨(w, x), mem2, ?_⟩
        have hw4raw : G'.anc g w = true := (LiftAgrees.anc_iff L hlf hw1.1).mp hw4
        rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨hw4raw, bne_iff_ne.mpr hw5⟩)]
        exact congrArg some hw6
    · refine Lfp.next (Lfp.seed (List.mem_singleton_self _)) ?_
      show z ∈ levelEmit G' st g lf (lf x)
      unfold levelEmit
      rw [List.mem_append]
      refine Or.inr ?_
      rw [List.mem_filterMap]
      refine ⟨p, hp, ?_⟩
      have pv : p.1 ∈ G'.verts := (hent (lf x) p.1 p.2 hp).2
      have h3raw : G'.anc g p.1 = true := (LiftAgrees.anc_iff L hlf pv).mp h3
      rw [if_pos (by rw [Bool.and_eq_true]; exact ⟨h3raw, bne_iff_ne.mpr h4⟩)]
      exact congrArg some h5

/-- **`alg:inc-driver`'s gap (1), closed.** Seeding the level closure with the real dispatch's
`loopPreds(x,g)` list, together with the singleton `[lf x]`, gives EXACTLY the same closure as
the singleton alone -- so `level_exact`'s single-seed correctness carries over unchanged to the
literal dispatch program. -/
theorem loopPreds_seeding_redundant (S : InsSet C C' verts O x y) {done R' : List Nat} {g : Nat}
    (eq : O = done ++ g :: R') (ag : Aff C x y g) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    let G' := FlowOf C' verts
    let st := done.foldl (step G') CState.init
    let lf := flh G'.anc (Mf C C' verts O done) g n
    ∀ z, Lfp (lf x :: loopPreds (CollEnv.ofState G' st lf) x g) (levelEmit G' st g lf) z ↔
      Lfp [lf x] (levelEmit G' st g lf) z := by
  intro G' st lf z
  have sub : ∀ t ∈ loopPreds (CollEnv.ofState G' st lf) x g, Lfp [lf x] (levelEmit G' st g lf) t :=
    loopPreds_within_level_closure S eq ag n hn
  exact Lfp.seeds_redundant sub

end

end LNF.Irreducible
