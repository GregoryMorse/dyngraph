module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.NonTreeInsert
public import LNF.Irreducible.DispatchHdrReal
import LNF.Irreducible.PrefixFacts

public section

/-! The real claim lists of the back/cross insertion dispatch (`irred:alg:inc-driver`).

`nontree_insert_records` takes the claim list of every affected stage as a hypothesis: its members
must be post-state level members of the stage (`hcl1`), and it must contain every new level member and
every affected one (`hcl2`).  Here the lists are the ones the real dispatch pops: at stage `g` the
worklist closure seeded with the literal `loopPreds` collector, against the dispatch state before `g`
(`dfoldReal`, whose header side is `dispatch_headers_real`).  Both hypotheses hold, so the header and
record runs of one dispatch are exact together (`nontree_insert_real`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- The claim list of the real dispatch at stage `g`: the vertices its `loopPreds`-seeded worklist
closure pops, read against the dispatch state before `g` (empty off the loop order). -/
@[expose] noncomputable def realCl (C C' : NConf Nat) (verts O : List Nat) (x y n g : Nat) : List Nat :=
  if g ∈ O then
    verts.filter fun u => decide (Lfp
      (loopPreds (CollEnv.ofState (FlowOf C' verts) (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).1
        (flh (FlowOf C' verts).anc (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n)) x g)
      (levelEmit (FlowOf C' verts) (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).1 g
        (flh (FlowOf C' verts).anc (dfoldReal C C' verts O x y n (O.take (O.idxOf g))).2 g n)) u)
  else []

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- The climb on the post-state header map from a member of `u`'s chain stops at `u`, when `u`'s
header is the climb's head. -/
theorem flh_post_chain (S : InsSet C C' verts O x y) {g u : Nat}
    (hu : (KK C' verts O).hdr u = some g) :
    ∀ n a, prk C'.jungle verts a < n → Chain (KK C' verts O) a u →
      flh (FlowOf C' verts).anc (KK C' verts O).hdr g n a = u := by
  have lam := laminarity C' verts S.edgeIn' S.parentIn' S.memO S.sort'
  have chAnc : ∀ {a b}, Chain (KK C' verts O) a b → C'.jungle.Anc b a :=
    fun ch => chain_up (fun v q e' => (lam.1 v q e').1) ch
  have lu := lam.1 u g hu
  intro n
  induction n with
  | zero => intro a h; omega
  | succ n ih =>
    intro a ha ch
    cases ch with
    | refl _ =>
      have : (FlowOf C' verts).anc g g = true :=
        (ofConfiguration_anc C' verts g g).mpr (ancestor_refl' C'.jungle g)
      simp [flh, hu, this]
    | @step _ p _ e rest =>
      have lp := lam.1 a p e
      have na : (FlowOf C' verts).anc p g = false := by
        cases hb : (FlowOf C' verts).anc p g
        · rfl
        · exfalso
          have pg := (ofConfiguration_anc C' verts p g).mp hb
          exact lu.2.1 (ancestor_antisymm' lu.1 (ancestor_trans' (chAnc rest) pg))
      simp only [flh, e, na, Bool.false_eq_true, ite_false]
      exact ih p (Nat.lt_of_lt_of_le (prk_lt C'.jungle verts ((S.memO p).mp lp.2.2)
        (proper_ancestor_pre_lt' lp.1 lp.2.1)) (Nat.le_of_lt_succ ha)) rest

/-- **One level's claims.** At an affected stage `g`, the vertices the idealized closure pops have
post-state header `g`, and every post-state level member of `g` that is new or itself affected is
popped. -/
theorem level_claims (S : InsSet C C' verts O x y) {done R' : List Nat} {g : Nat}
    (eq : O = done ++ g :: R') (ag : Aff C x y g) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    let G' := FlowOf C' verts
    let st := done.foldl (step G') CState.init
    let lf := flh G'.anc (Mf C C' verts O done) g n
    ∀ u, (Lfp [lf x] (levelEmit G' st g lf) u → (KK C' verts O).hdr u = some g) ∧
      ((KK C' verts O).hdr u = some g → ((KK C verts O).hdr u ≠ some g ∨ Aff C x y u) →
        Lfp [lf x] (levelEmit G' st g lf) u) := by
  intro G' st lf
  have c : Ctx G' O done g R' := S.ctx' eq
  obtain ⟨S0, _⟩ := prefix_stage c
  have hn' : ∀ w ∈ G'.verts, G'.rk w < n := hn
  have L : LiftAgrees G' st g lf :=
    liftAgrees_of_mixed c (Mf C C' verts O done) n hn' (fun u p _ e => mf_hA S c u p e) (mf_hB S c)
      (fun u p e => mf_hC S done u p e)
  have xg : x ≠ g := S.aff_ne ag
  have ax : G'.anc g x = true := by
    rw [ofConfiguration_anc, S.anc']; exact ag.1
  have entV : ∀ gg p, p ∈ st.ent gg → p.1 ∈ G'.verts := fun gg p m => (S0.ent gg p.1 p.2 m).2.2.1
  obtain ⟨lfx, _, _⟩ := emit_cond c S0 L S.xv ax xg
  -- `x` lies in the post-state body of every affected stage
  have lbA : ∀ q, Aff C x y q → LocalBody C'.edge (C'.jungle.Anc q) q x := by
    intro q aq
    have lby' := S.lb_mono aq.2
    have px : C'.jungle.Anc q x := by rw [S.anc']; exact aq.1
    exact ⟨px, reach_trans (Reach.tail Reach.refl ⟨px, lby'.1, (S.edge' x y).mpr (Or.inr ⟨rfl, rfl⟩)⟩)
      lby'.2⟩
  have bodyId := body_identity_configuration C' verts S.edgeIn' S.parentIn' S.memO S.sort' eq
  have seedF : Fact G' st g (.b (st.rho x)) :=
    fact_of_body c S0 S.xv ax xg ((bodyId x ((S.memO x).mpr S.xv)).mpr (lbA g ag))
  have seeds : ∀ s ∈ [lf x], Fact G' st g (.b s) := by
    intro s hs
    rw [List.mem_singleton] at hs
    rw [hs, lfx]; exact seedF
  intro u
  constructor
  · intro l
    have f := level_sound L entV seeds l
    have rne : u ≠ g := by
      have ok := fact_ok c S0 f
      intro e
      have : u ∈ done := ok.2.1
      exact c.done_not this (by rw [e]; simp)
    exact fact_hdr_final c f rne
  · intro hu cond
    have gnd : g ∉ done := fun d => c.done_not d (by simp)
    rcases cond with nw | au
    · -- a new member: the level step changes its maintained header
      have lh := (level_exact S eq ag n hn u).2
      refine Classical.byContradiction fun nl => ?_
      have e1 : Mf C C' verts O (done ++ [g]) u = some g := mf_done hu (by simp)
      have e2 : Mf C C' verts O done u = (KK C verts O).hdr u :=
        mf_notdone (fun p e => by rw [hu] at e; cases e; exact gnd)
      exact nw (by rw [← e2, ← lh nl, e1])
    · -- an affected member is the seed itself
      refine Lfp.seed (List.mem_singleton.mpr ?_)
      have uO : u ∈ O := collapse_hdr_mem (ofConfiguration_good C' verts S.edgeIn' S.parentIn')
        S.memO S.sort' hu
      have xO : x ∈ O := (S.memO x).mpr S.xv
      have chx : Chain (KK C' verts O) x u := (S.chainK' uO xO).mpr (lbA u au)
      have fl := flh_eq_rho c S.xv ax xg n (hn x S.xv)
      rw [lfx, ← fl]
      exact (flh_post_chain S hu n x (hn x S.xv) chx).symm

open Classical in
/-- **The real dispatch's claim lists satisfy the claim hypotheses** of `nontree_insert_records`. -/
theorem realCl_spec (S : InsSet C C' verts O x y) (n : Nat)
    (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) {g : Nat} (ag : Aff C x y g) :
    (∀ v, v ∈ realCl C C' verts O x y n g → (KK C' verts O).hdr v = some g) ∧
    (∀ v, (KK C' verts O).hdr v = some g → ((KK C verts O).hdr v ≠ some g ∨ Aff C x y v) →
      v ∈ realCl C C' verts O x y n g) := by
  by_cases gO : g ∈ O
  · have hk : O.idxOf g < O.length := List.idxOf_lt_length_of_mem gO
    have gk : O[O.idxOf g] = g := List.getElem_idxOf hk
    have eq : O = O.take (O.idxOf g) ++ g :: O.drop (O.idxOf g + 1) := by
      conv => lhs; rw [← List.take_append_drop (O.idxOf g) O]
      rw [List.drop_eq_getElem_cons hk, gk]
    obtain ⟨d1, d2⟩ := dfoldReal_eq S n hn (O.idxOf g) (Nat.le_of_lt hk)
    have lc := level_claims S eq ag n hn
    have equiv := fun u => Lfp.seeds_equiv
      (seeds1 := [flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n x])
      (seeds2 := loopPreds (CollEnv.ofState (FlowOf C' verts)
        ((O.take (O.idxOf g)).foldl (step (FlowOf C' verts)) CState.init)
        (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n)) x g)
      (emit := levelEmit (FlowOf C' verts) ((O.take (O.idxOf g)).foldl (step (FlowOf C' verts))
        CState.init) g (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n))
      (h1 := loopPreds_within_level_closure S eq ag n hn)
      (h2 := fun t ht => by
        rw [List.mem_singleton] at ht
        subst ht
        exact Lfp.seed (by unfold loopPreds; exact List.mem_cons_self))
      (z := u)
    have mem : ∀ v, v ∈ realCl C C' verts O x y n g ↔ v ∈ verts ∧
        Lfp [flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n x]
          (levelEmit (FlowOf C' verts) ((O.take (O.idxOf g)).foldl (step (FlowOf C' verts))
            CState.init) g (flh (FlowOf C' verts).anc (Mf C C' verts O (O.take (O.idxOf g))) g n)) v := by
      intro v
      unfold realCl
      rw [if_pos gO, List.mem_filter, d1, d2, decide_eq_true_iff]
      exact and_congr_right fun _ => (equiv v).symm
    refine ⟨fun v hv => (lc v).1 ((mem v).mp hv).2, fun v hv cond => (mem v).mpr ⟨?_, (lc v).2 hv cond⟩⟩
    exact (S.memO v).mp (collapse_hdr_mem (ofConfiguration_good C' verts S.edgeIn' S.parentIn')
      S.memO S.sort' hv)
  · refine ⟨fun v hv => ?_, fun v hv _ => ?_⟩
    · unfold realCl at hv; rw [if_neg gO] at hv; cases hv
    · exact absurd ((laminarity C' verts S.edgeIn' S.parentIn' S.memO S.sort').1 v g hv).2.2 gO

/-- **The real back/cross insertion dispatch is exact.** From the exact pre-state, the walk
`propagateIrreducible(H[y], y, x)` followed by the dispatch -- at every affected stage, inner first,
mark the head and claim the vertices its `loopPreds`-seeded worklist closure pops, each claim running
the real `propagate` on the `loopPredsActual` groups outside `T(head)` -- leaves every record dictionary
and every loop type equal to the post-state ones, and the dispatch's maintained header map equal to the
post-state header map. -/
theorem nontree_insert_real (S : InsSet C C' verts O x y) (nex : ¬ C.edge x y)
    (anc : Nat → Nat → Bool) (hanc : ∀ a b, anc a b = true ↔ C.jungle.Anc a b) (ms0 : MState)
    (h0 : ∀ k ∈ verts, ∀ e f, ms0.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    (ht0 : ∀ k ∈ verts, ms0.typ k = (KK C verts O).typ k)
    (nu : Nat) (hnu : prk C.jungle verts y ≤ nu) (fuel : Nat)
    {env : Nat → Nat → MState → CollEnv} (E : EnvOk C' verts env)
    (n : Nat) (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    (∀ k ∈ verts, ∀ e f,
      (insRec C C' verts O anc x y nu fuel env (realCl C C' verts O x y n) ms0).ent k e f ↔
        Records C'.edge (C'.jungle.Anc k) k f e) ∧
    (∀ k ∈ verts, (insRec C C' verts O anc x y nu fuel env (realCl C C' verts O x y n) ms0).typ k =
      (KK C' verts O).typ k) ∧
    (dfoldReal C C' verts O x y n O).2 = (KK C' verts O).hdr :=
  have R := nontree_insert_records S nex anc hanc ms0 h0 ht0 nu hnu fuel E (realCl C C' verts O x y n)
    (fun _ v ag hv => (realCl_spec S n hn ag).1 v hv)
    (fun _ v ag hv cond => (realCl_spec S n hn ag).2 v hv cond)
  ⟨R.1, R.2, dispatch_headers_real S n hn⟩

end

end LNF.Irreducible
