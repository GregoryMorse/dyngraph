module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.Phase24Cost

public section

/-! The cost of the composed update drivers (`irred:prop:worst`).

Each branch of the insertion and deletion drivers of `CompleteUpdate` is charged by the cost models
of its phases: the record walks (`propCost`, `unpropCost`), the back/cross insertion dispatch
(`insCost`), the Phase-2 climbs (`DetachRunC`), the Phase-3 rebuild (`delCost3`), the Phase-4 cone
sweep (`coneCost`) and lift sweep (`regSweepCost`).  `IncCost` and `DecCost` are the driver runs
annotated with that cost, with every walk and climb fuel at most `P` (the real algorithm has no fuel:
its walks stop at the top of the chain, which `P`, a bound on the preorder numbers, never cuts
short).  Every annotated run is a run of the driver (`IncCost.step`, `DecCost.step`), every
Phase-2 climb run carries its cost (`run_costed`), a run with canonical fuels always exists
(`inc_cost_total`, `dec_cost_total`), and every annotated run from an exact pre-state costs at
most

`1 + P·scan + 6·n·(P + 1) + (m + R)·(3 + 2·P + (W + 1)·scan)`

with `n = |verts|`, `m` the post-state edge count, `R` the post-state record size and `W` a bound on
the levels of the dispatch and Phase-3 walks (`inc_cost_le`, `dec_cost_le`).  With `P = O(n)`,
`scan = R_max` and the one-level walks of FIXES I16 (`W = 0`, which the canonical runs use) this is
`O(n² + (m + R)·(n + R_max))`.  `inc_correct_costed` and `dec_correct_costed` package existence, exactness of the
post-state and the bound.  Not charged here: the worklist pops that compute the dispatch claim
lists, and the Phase-1 candidate collection (candidate sets are predicates in this model). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Cone-sweep neighbour lists against record counts -/

open Classical in
theorem sweepNb_length_le (C' : NConf Nat) (verts : List Nat) (ms : MState) (b : Nat)
    (hE : ∀ e f, ms.ent b e f → e ∈ verts) :
    (sweepNb C' verts ms b).length ≤ (verts.filter fun u => decide (C'.edge u b)).length +
      (verts.map fun e => verts.countP (fun f => decide (ms.ent b e f))).sum := by
  unfold sweepNb
  rw [List.length_append]
  refine Nat.add_le_add ?_ ?_
  · rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left (fun f _ h => ?_)
    simp only [decide_eq_true_eq] at h ⊢
    exact h.1
  · rw [← List.countP_eq_length_filter,
      ← countP_ite_one verts (fun f => ∃ e, ms.ent b e f ∧ ¬ C'.jungle.Anc e f)]
    calc (verts.map fun f => if ∃ e, ms.ent b e f ∧ ¬ C'.jungle.Anc e f then 1 else 0).sum
        ≤ (verts.map fun f => verts.countP (fun e => decide (ms.ent b e f))).sum := by
          refine sum_map_le_of_mem verts _ _ (fun f _ => ?_)
          by_cases h : ∃ e, ms.ent b e f ∧ ¬ C'.jungle.Anc e f
          · rw [if_pos h]
            obtain ⟨e, he, _⟩ := h
            exact List.countP_pos_iff.mpr ⟨e, hE e f he, by simpa using he⟩
          · rw [if_neg h]; exact Nat.zero_le _
      _ = (verts.map fun e => verts.countP (fun f => decide (ms.ent b e f))).sum :=
          sum_countP_swap (fun f e => ms.ent b e f) verts verts

theorem coneSweep_seen (nb : Nat → List Nat) (ok : Nat → Prop) (U : List Nat) (nd : U.Nodup)
    (nbU : ∀ v ∈ U, ∀ w ∈ nb v, w ∈ U) :
    ∀ (fuel : Nat) (st : List Nat × List Nat), (∀ v ∈ st.1, v ∈ U) → st.2.Nodup →
      (∀ v ∈ st.2, v ∈ U) →
      (coneSweep nb ok fuel st).2.Nodup ∧ ∀ v ∈ (coneSweep nb ok fuel st).2, v ∈ U := by
  classical
  intro fuel
  induction fuel with
  | zero => intro st _ snd sU; exact ⟨snd, sU⟩
  | succ fuel ih =>
    intro st wlU snd sU
    have wl' := (coneStep_pot nb ok U nd nbU st wlU).2
    obtain ⟨wl, seen⟩ := st
    show (coneSweep nb ok fuel (coneStep nb ok (wl, seen))).2.Nodup ∧
      ∀ v ∈ (coneSweep nb ok fuel (coneStep nb ok (wl, seen))).2, v ∈ U
    apply ih _ wl'
    · cases wl with
      | nil => exact snd
      | cons v wl =>
        by_cases hv : v ∈ seen
        · simp only [coneStep, hv, ↓reduceIte]; exact snd
        · simp only [coneStep, hv, ↓reduceIte]; exact List.nodup_cons.mpr ⟨hv, snd⟩
    · cases wl with
      | nil => exact sU
      | cons v wl =>
        by_cases hv : v ∈ seen
        · simp only [coneStep, hv, ↓reduceIte]; exact sU
        · simp only [coneStep, hv, ↓reduceIte]
          intro u hu
          rcases List.mem_cons.mp hu with e | h
          · rw [e]; exact wlU v List.mem_cons_self
          · exact sU u h

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

open Classical in
/-- **The cone sweep over an exact dictionary costs at most `|wl₀| + n + 2·(m + R)`.** -/
theorem cone_cost_exact (D : P3Set C C' verts O Oc) (vnd : verts.Nodup) (ms : MState)
    (hF : ∀ k ∈ verts, ∀ e f, ms.ent k e f ↔ Records C'.edge (C'.jungle.Anc k) k f e)
    (ok : Nat → Prop) (fuel : Nat) (wl0 : List Nat) (hwl : ∀ w ∈ wl0, w ∈ verts) :
    coneCost (sweepNb C' verts ms) ok fuel (wl0, []) ≤
      wl0.length + verts.length + (edgeCount C' verts + recSize (KK C' verts O) verts O) * 2 := by
  have nbU : ∀ v ∈ verts, ∀ w ∈ sweepNb C' verts ms v, w ∈ verts := by
    intro v _ w hw
    unfold sweepNb at hw
    rcases List.mem_append.mp hw with h | h
    · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp h).1
  have c := coneCost_le (sweepNb C' verts ms) ok verts vnd nbU fuel (wl0, []) hwl
  rw [conePot_init] at c
  have per : ∀ u ∈ verts, 1 + 2 * (sweepNb C' verts ms u).length ≤
      1 + ((verts.filter fun w => decide (C'.edge w u)).length +
        recCount (KK C' verts O) verts u) * 2 := by
    intro u uv
    have hE : ∀ e f, ms.ent u e f → e ∈ verts := fun e f m =>
      (D.edgeIn f e ((hF u uv e f).mp m).2.2.1).2
    have l := sweepNb_length_le C' verts ms u hE
    rw [entries_exact' C' verts O D.edgeIn D.parentIn D.memO D.sort ms hF uv] at l
    omega
  have s1 := sum_map_le_of_mem verts _ _ per
  have s2 : (verts.map fun u => 1 + ((verts.filter fun w => decide (C'.edge w u)).length +
      recCount (KK C' verts O) verts u) * 2).sum =
      verts.length + ((verts.map fun v => (verts.filter fun w => decide (C'.edge w v)).length).sum +
        (verts.map (recCount (KK C' verts O) verts)).sum) * 2 :=
    sum_one_add_mul verts (fun v => (verts.filter fun w => decide (C'.edge w v)).length)
      (recCount (KK C' verts O) verts) 2
  rw [sum_pred_edgeCount] at s2
  have s3 : (verts.map (recCount (KK C' verts O) verts)).sum ≤ recSize (KK C' verts O) verts O :=
    sum_le_of_nodup_subset (recCount (KK C' verts O) verts) verts O vnd (fun v hv => (D.memO v).mpr hv)
  have s5 := Nat.mul_le_mul_right 2 (Nat.add_le_add_left s3 (edgeCount C' verts))
  omega

/-- The vertices a cone sweep visits are distinct vertices of `verts`. -/
theorem cone_visited (C' : NConf Nat) (verts : List Nat) (vnd : verts.Nodup) (ms : MState)
    (ok : Nat → Prop) (fuel : Nat) (wl0 : List Nat) (hwl : ∀ w ∈ wl0, w ∈ verts) :
    (coneSweep (sweepNb C' verts ms) ok fuel (wl0, [])).2.length ≤ verts.length := by
  have nbU : ∀ v ∈ verts, ∀ w ∈ sweepNb C' verts ms v, w ∈ verts := by
    intro v _ w hw
    unfold sweepNb at hw
    rcases List.mem_append.mp hw with h | h
    · exact (List.mem_filter.mp h).1
    · exact (List.mem_filter.mp h).1
  obtain ⟨nd, sub⟩ := coneSweep_seen (sweepNb C' verts ms) ok verts vnd nbU fuel (wl0, []) hwl
    List.nodup_nil (fun _ h => by cases h)
  exact nodup_length_le _ verts nd sub

theorem order_length (D : P3Set C C' verts O Oc) (vnd : verts.Nodup) : O.length ≤ verts.length :=
  nodup_length_le O verts (D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt))
    (fun v hv => (D.memO v).mp hv)

open Classical in
/-- **Phase 3 with the popped claim lists** costs at most `|O| + n + (m + R)·(1 + F + n·scan)`. -/
theorem popList_cost (D : P3Set C C' verts O Oc) (vnd : verts.Nodup) (All : Nat → Prop)
    (M : Nat → Option Nat) (F n scan : Nat) (ms0 : MState)
    (R4 : ∀ done h R', O = done ++ h :: R' → R4Stage C C' verts O Oc done All M h F F)
    (hF : ∀ k ∈ verts, ∀ e f,
      (delState C C' verts O Oc All M (popList C C' verts Oc All M F) n F ms0).ent k e f ↔
        Records C'.edge (C'.jungle.Anc k) k f e) :
    delCost3 C C' verts O Oc All M (popList C C' verts Oc All M F) n F scan ms0 ≤
      O.length + verts.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (1 + F + n * scan) := by
  refine delCost3_le D vnd All M _ n F scan ms0 (fun d h => by unfold popList; exact vnd.filter _)
    (fun d h v hv => by unfold popList at hv; exact (List.mem_filter.mp hv).1) ?_ hF
  intro d h R' eq _ v hv
  have p := (popList_spec D All M F R4 d h R' eq v).mp hv
  exact (R4 d h R' eq).2.1 v p.1 p.2

/-- **Phase 2 costs at most `n · (P + 1)`** for any candidate set inside `verts` satisfying the
static-target hypothesis, `P` bounding the pre-state preorder ranks (`P = n` suffices). -/
theorem phase2_cost (D : P3Set C C' verts O Oc) (vnd : verts.Nodup) (All : Nat → Prop)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    (allV : ∀ v, All v → v ∈ verts) (P : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    {l : List Nat} {M : Nat → Option Nat} {c : Nat}
    (rc : DetachRunC (KK C verts Oc) C'.jungle All l M c) : c ≤ verts.length * (P + 1) := by
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have hK0 : ∀ v p, (KK C verts Oc).hdr v = some p → C.jungle.Anc p v ∧ p ≠ v :=
    fun v p hp => ⟨(lamC.1 v p hp).1, (lamC.1 v p hp).2.1⟩
  have hKO : ∀ v p, (KK C verts Oc).hdr v = some p → p ∈ Oc := fun v p hp => (lamC.1 v p hp).2.2
  have hF0 : ∀ v p, (KK C verts Oc).hdr v = some p → prk C.jungle verts p < P :=
    fun v p hp => hP p ((D.memOc p).mp (hKO v p hp))
  have b := detachRunC_le (prk C.jungle verts) (fun run v p hv =>
    prk_lt C.jungle verts ((D.memOc p).mp (m_mem_of_run hB acyc hKO run v p hv))
      (proper_ancestor_pre_lt' (m_anc_of_run_by hB acyc hK0 run v p hv).1
        (m_anc_of_run_by hB acyc hK0 run v p hv).2)) P hF0 rc
  obtain ⟨lnd, lall⟩ := rc.run.list
  have ll := nodup_length_le l verts lnd (fun v hv => allV v (lall v hv))
  exact Nat.le_trans b (Nat.mul_le_mul_right _ ll)

/-! ### The branch costs -/

/-- The work of an adopting tree-edge insertion: Phase 2, Phase 3, the lift sweep of `lw`. -/
noncomputable abbrev treeInsCost (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (M : Nat → Option Nat) (c F n scan : Nat) (lw : List Nat) (ms0 : MState) : Nat :=
  1 + c + delCost3 C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
      (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F scan ms0 +
    regSweepCost C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M (fun _ => True) F lw

theorem tree_insert_cost (D : P3Set C C' verts O Oc) (U : InsUpdate C C' x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts Oc s) {l : List Nat} {M : Nat → Option Nat} {c : Nat}
    (rc : DetachRunC (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M c)
    (hl : ∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (n : Nat) (hn : 1 ≤ n)
    (lw : List Nat) (hlw : ∀ v ∈ verts, C'.jungle.Anc y v → v ∈ lw) (lwnd : lw.Nodup)
    (lwv : ∀ v ∈ lw, v ∈ verts) (P scan : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P) :
    treeInsCost C C' verts O Oc y M c F n scan lw s.ms ≤
      1 + verts.length * (P + 1) + verts.length + verts.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (1 + F + n * scan) +
        verts.length * (F + 1) := by
  have R := r1Ctx_of D U
  have ex := (tree_insert_case D U s hs rc.run hl F hF n hn lw hlw).2.1
  have p2 := phase2_cost D vnd _ (candset_ins_hB U (fun v p e => (R.hdrAnc v p e).1))
    (fun v hc => candsetIns_mem_verts D R hc) P hP rc
  have p3 := popList_cost D vnd _ M F n scan s.ms (fun done h R' eq =>
    r4_full_ins_adopt D R ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
      F F hF (Nat.le_refl F) rc.run hl) ex
  have p4 := regSweepCost_le C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M
    (fun _ => True) F lw
  have lwl := Nat.mul_le_mul_right (F + 1) (nodup_length_le lw verts lwnd lwv)
  have ol := order_length D vnd
  unfold treeInsCost
  omega

/-- The work of a tree-edge deletion: Phase 2, Phase 3, the cone sweep and the lift sweep. -/
noncomputable abbrev treeDelCost (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (top : Option Nat) (M : Nat → Option Nat) (c F n scan fuel : Nat) (wl0 : List Nat)
    (ms0 : MState) : Nat :=
  1 + c + delCost3 C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F scan ms0 +
    coneCost (sweepNb C' verts (delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, []) +
    regSweepCost C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
      (delVisited C' verts top (delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0) fuel wl0)

theorem tree_delete_cost (D : P3Set C C' verts O Oc) (U : DelUpdate C C' x y) {top : Option Nat}
    (topN : NcaO C'.jungle top x y)
    (d6 : ∀ u, C'.jungle.parent u ≠ C.jungle.parent u → AncO C'.jungle top (some u))
    (vnd : verts.Nodup) (s : LState) (hs : Exact C verts Oc s) {l : List Nat}
    {M : Nat → Option Nat} {c : Nat}
    (rc : DetachRunC (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M c)
    (hl : ∀ v, delCand C C' verts Oc y top v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (n : Nat) (hn : 1 ≤ n)
    (wl0 : List Nat) (hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0)
    (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel)
    (P scan : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P) :
    treeDelCost C C' verts O Oc y top M c F n scan fuel wl0 s.ms ≤
      1 + verts.length * (P + 1) + verts.length + verts.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (1 + F + n * scan) +
        (wl0.length + verts.length + (edgeCount C' verts + recSize (KK C' verts O) verts O) * 2) +
        verts.length * (F + 1) := by
  have R := delCtx_of D U topN d6
  have ex := (tree_delete_case D U topN d6 s hs rc.run hl F hF n hn wl0 hseed hwl fuel hfuel).2.1
  have p2 := phase2_cost D vnd _ (candset_hB R) (fun v hc => candset_mem_verts D R hc) P hP rc
  have p3 := popList_cost D vnd _ M F n scan s.ms (fun done h R' eq =>
    r4_full_tree_del D R ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩
      F F hF (Nat.le_refl F) rc.run hl) ex
  have p3' : delCost3 C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F scan s.ms ≤
      O.length + verts.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (1 + F + n * scan) := p3
  have cn : coneCost (sweepNb C' verts (delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, []) ≤
      wl0.length + verts.length + (edgeCount C' verts + recSize (KK C' verts O) verts O) * 2 :=
    cone_cost_exact D vnd _ ex (fun w => ¬ AncO C'.jungle (some w) top) fuel wl0 hwl
  have vis : (delVisited C' verts top (delState C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms) fuel wl0).length ≤
      verts.length :=
    cone_visited C' verts vnd _ (fun w => ¬ AncO C'.jungle (some w) top) fuel wl0 hwl
  have p4 := regSweepCost_le C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
    (delVisited C' verts top (delState C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms) fuel wl0)
  have vl := Nat.mul_le_mul_right (F + 1) vis
  have ol := order_length D vnd
  unfold treeDelCost
  omega

/-- The work of a back or back-cross deletion: the record walk, Phases 2-3 over the affected
stages, the cone sweep and the lift sweep. -/
noncomputable abbrev ntDelCost (C C' : NConf Nat) (verts O : List Nat) (x y : Nat)
    (M : Nat → Option Nat) (c F n nu H scan fuel : Nat) (wl0 : List Nat) (ms0 : MState) : Nat :=
  1 + unpropCost (KK C verts O).hdr y x scan nu ((KK C verts O).hdr y) ms0 + c +
    delCost3 C C' verts O O (Aff C' x y) M (popList C C' verts O (Aff C' x y) M F) n F scan
      (ntPre C verts O x y nu ms0) +
    coneCost (sweepNb C' verts (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F)
        n F nu ms0)) (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel (wl0, []) +
    regSweepCost C C' verts O O (Aff C' x y) M (fun _ => True) F
      (ntVisited C' verts H (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F)
        n F nu ms0) fuel wl0)

theorem nontree_delete_cost (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b) (ex : C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts O s) {l : List Nat} {M : Nat → Option Nat} {c : Nat}
    (rc : DetachRunC (KK C verts O) C'.jungle (Aff C' x y) l M c)
    (hl : ∀ v, Aff C' x y v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (n : Nat) (hn : 1 ≤ n)
    (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (H : Nat) (hH : ∀ c, Aff C' x y c → C'.jungle.Anc H c)
    (wl0 : List Nat) (hx : x ∈ wl0) (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel)
    (P scan : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P) :
    ntDelCost C C' verts O x y M c F n nu H scan fuel wl0 s.ms ≤
      1 + nu * scan + verts.length * (P + 1) + verts.length + verts.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (1 + F + n * scan) +
        (wl0.length + verts.length + (edgeCount C' verts + recSize (KK C' verts O) verts O) * 2) +
        verts.length * (F + 1) := by
  have DS := delSet_of D hj he ex xv yv na
  have ext := (nontree_delete_case D hj he ex xv yv na s hs rc.run hl F hF n hn nu hnu H hH wl0 hx
    hwl fuel hfuel).2.1
  have affV : ∀ v, Aff C' x y v → v ∈ verts := fun v av => anc_mem_of_target D.parentIn av.1 xv
  have p1 := unpropCost_le (KK C verts O).hdr y x scan nu ((KK C verts O).hdr y) s.ms
  have p2 := phase2_cost D vnd _ (del_hB DS) affV P hP rc
  have hcovB : ∀ p ∈ O, ¬ Aff C' x y p → ¬ BDiffers C C' p := fun p _ np => DS.body_keep np
  have p3 := popList_cost D vnd _ M F n scan (ntPre C verts O x y nu s.ms) (fun done h R' eq =>
    r4_stage_full D (Aff C' x y) (del_hBk DS)
      ⟨ofConfiguration_good C' verts D.edgeIn D.parentIn, D.memO, eq, D.sort⟩ F F hF
      (Nat.le_refl F) hcovB (del_hB DS) rc.run hl) ext
  have cn : coneCost (sweepNb C' verts (ntState C C' verts O x y M
        (popList C C' verts O (Aff C' x y) M F) n F nu s.ms))
      (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel (wl0, []) ≤
      wl0.length + verts.length + (edgeCount C' verts + recSize (KK C' verts O) verts O) * 2 :=
    cone_cost_exact D vnd _ ext (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel wl0 hwl
  have vis : (ntVisited C' verts H (ntState C C' verts O x y M
      (popList C C' verts O (Aff C' x y) M F) n F nu s.ms) fuel wl0).length ≤ verts.length :=
    cone_visited C' verts vnd _ (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel wl0 hwl
  have p4 := regSweepCost_le C C' verts O O (Aff C' x y) M (fun _ => True) F
    (ntVisited C' verts H (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F)
      n F nu s.ms) fuel wl0)
  have vl := Nat.mul_le_mul_right (F + 1) vis
  have ol := order_length D vnd
  unfold ntDelCost
  omega

end

/-! ### The costed drivers -/

/-- The closed-form bound of every update:
`1 + P·scan + 6·n·(P + 1) + (m + R)·(3 + 2·P + (W + 1)·scan)`, `P` bounding the climbs and the
forward walk, `W` the levels of a dispatch or Phase-3 walk. -/
@[expose] def costBound (nV mE R P W scan : Nat) : Nat :=
  1 + P * scan + 6 * (nV * (P + 1)) + (mE + R) * (3 + 2 * P + (W + 1) * scan)

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- A run of the insertion driver annotated with its work, every fuel at most `P`. -/
inductive IncCost (C C' : NConf Nat) (verts O Oc : List Nat) (x y P W scan : Nat) (s : LState) :
    LState → Nat → Prop
  | self : x = y → IncCost C C' verts O Oc x y P W scan s ⟨s.hdr, selfRetype s.ms x .nonheader .self⟩ 1
  | fwd (n : Nat) : C'.jungle = C.jungle → C.jungle.Anc x y → x ≠ y →
      prk C.jungle verts y ≤ n → n ≤ P →
      IncCost C C' verts O Oc x y P W scan s
        ⟨s.hdr, (propagate (Flow.ofConfiguration C verts).anc s.hdr y x n (s.hdr y) s.ms).2⟩
        (1 + propCost (Flow.ofConfiguration C verts).anc s.hdr y x scan n (s.hdr y) s.ms)
  | nontree (nu fuel n : Nat) : C'.jungle = C.jungle → ¬ C.jungle.Anc x y →
      prk C.jungle verts y ≤ nu → (∀ w ∈ verts, prk C'.jungle verts w < n) →
      nu ≤ P → fuel ≤ W → n ≤ P →
      IncCost C C' verts O Oc x y P W scan s ⟨(dfoldReal C C' verts Oc x y n Oc).2,
        insRec C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel
          (envReal C C' verts Oc x y n) (realCl C C' verts Oc x y n) s.ms⟩
        (1 + insCost C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel scan n s.ms)
  | tree {l : List Nat} {M : Nat → Option Nat} {c : Nat} (F n : Nat) (lw : List Nat) :
      InsUpdate C C' x y →
      DetachRunC (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M c →
      (∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n →
      (∀ v ∈ verts, C'.jungle.Anc y v → v ∈ lw) → lw.Nodup → (∀ v ∈ lw, v ∈ verts) →
      F ≤ P → n ≤ W + 1 →
      IncCost C C' verts O Oc x y P W scan s
        ⟨onVerts verts (regSweep C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M
          (fun _ => True) F lw),
         delState C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
          (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F s.ms⟩
        (treeInsCost C C' verts O Oc y M c F n scan lw s.ms)

/-- A run of the deletion driver annotated with its work, every fuel at most `P`. -/
inductive DecCost (C C' : NConf Nat) (verts O Oc : List Nat) (x y : Nat) (top : Option Nat)
    (P W scan : Nat) (s : LState) : LState → Nat → Prop
  | self : x = y →
      DecCost C C' verts O Oc x y top P W scan s ⟨s.hdr, selfRetype s.ms x .self .nonheader⟩ 1
  | fwd (n : Nat) : C.jungle.parent y ≠ some x → C.jungle.Anc x y → x ≠ y →
      prk C.jungle verts y ≤ n → n ≤ P →
      DecCost C C' verts O Oc x y top P W scan s ⟨s.hdr, unpropagate s.hdr y x n (s.hdr y) s.ms⟩
        (1 + unpropCost s.hdr y x scan n (s.hdr y) s.ms)
  | nontree {l : List Nat} {M : Nat → Option Nat} {c : Nat} (F n nu H : Nat) (wl0 : List Nat)
      (fuel : Nat) :
      C.jungle.parent y ≠ some x → ¬ C.jungle.Anc x y →
      DetachRunC (KK C verts Oc) C'.jungle (Aff C' x y) l M c → (∀ v, Aff C' x y v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n → prk C.jungle verts y ≤ nu →
      (∀ c, Aff C' x y c → C'.jungle.Anc H c) → x ∈ wl0 → (∀ w ∈ wl0, w ∈ verts) →
      verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel →
      wl0.Nodup → F ≤ P → n ≤ W + 1 → nu ≤ P →
      DecCost C C' verts O Oc x y top P W scan s
        ⟨onVerts verts (regSweep C C' verts Oc Oc (Aff C' x y) M (fun _ => True) F
          (ntVisited C' verts H
            (ntState C C' verts Oc x y M (popList C C' verts Oc (Aff C' x y) M F) n F nu s.ms)
            fuel wl0)),
         ntState C C' verts Oc x y M (popList C C' verts Oc (Aff C' x y) M F) n F nu s.ms⟩
        (ntDelCost C C' verts Oc x y M c F n nu H scan fuel wl0 s.ms)
  | tree {l : List Nat} {M : Nat → Option Nat} {c : Nat} (F n : Nat) (wl0 : List Nat)
      (fuel : Nat) :
      C.jungle.parent y = some x →
      DetachRunC (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M c →
      (∀ v, delCand C C' verts Oc y top v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n →
      (∀ s, DelSeed C C' x y top s → s ∈ wl0) → (∀ w ∈ wl0, w ∈ verts) →
      verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel →
      wl0.Nodup → F ≤ P → n ≤ W + 1 →
      DecCost C C' verts O Oc x y top P W scan s
        ⟨onVerts verts (regSweep C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
          (delVisited C' verts top
            (delState C C' verts O Oc (delCand C C' verts Oc y top) M
              (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms) fuel wl0)),
         delState C C' verts O Oc (delCand C C' verts Oc y top) M
          (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms⟩
        (treeDelCost C C' verts O Oc y top M c F n scan fuel wl0 s.ms)

/-- An annotated run is a run of the insertion driver. -/
theorem IncCost.step {P W scan : Nat} {s s' : LState} {k : Nat}
    (r : IncCost C C' verts O Oc x y P W scan s s' k) : IncStep C C' verts O Oc x y s s' := by
  cases r with
  | self e => exact IncStep.self e
  | fwd n hj a xy hn _ => exact IncStep.fwd n hj a xy hn
  | nontree nu fuel n hj na hnu hn _ _ _ => exact IncStep.nontree nu fuel n hj na hnu hn
  | tree F n lw U rc hl hF hn hlw _ _ _ _ => exact IncStep.tree F n lw U rc.run hl hF hn hlw

/-- An annotated run is a run of the deletion driver. -/
theorem DecCost.step {top : Option Nat} {P W scan : Nat} {s s' : LState} {k : Nat}
    (r : DecCost C C' verts O Oc x y top P W scan s s' k) : DecStep C C' verts O Oc x y top s s' := by
  cases r with
  | self e => exact DecStep.self e
  | fwd n nt a xy hn _ => exact DecStep.fwd n nt a xy hn
  | nontree F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel _ _ _ _ =>
    exact DecStep.nontree F n nu H wl0 fuel nt na rc.run hl hF hn hnu hH hx hwl hfuel
  | tree F n wl0 fuel t rc hl hF hn hseed hwl hfuel _ _ _ =>
    exact DecStep.tree F n wl0 fuel t rc.run hl hF hn hseed hwl hfuel

theorem mR_mono (mR F n scan P W : Nat) (hF : F ≤ P) (hn : n ≤ W + 1) :
    mR * (1 + F + n * scan) + 2 * mR ≤ mR * (3 + 2 * P + (W + 1) * scan) := by
  have : n * scan ≤ (W + 1) * scan := Nat.mul_le_mul_right _ hn
  have h : mR * (1 + F + n * scan + 2) ≤ mR * (3 + 2 * P + (W + 1) * scan) :=
    Nat.mul_le_mul_left _ (by omega)
  rw [Nat.mul_add mR (1 + F + n * scan) 2, Nat.mul_comm mR 2] at h
  exact h

/-- **Every annotated insertion run from an exact pre-state costs at most `costBound`.** -/
theorem inc_cost_le (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W scan : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : IncCost C C' verts O Oc x y P W scan s s' k) :
    k ≤ costBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W scan := by
  unfold costBound
  cases r with
  | self _ => omega
  | fwd n _ _ _ _ nP =>
    have a := propCost_le (Flow.ofConfiguration C verts).anc s.hdr y x scan n (s.hdr y) s.ms
    have b : n * scan ≤ P * scan := Nat.mul_le_mul_right _ nP
    omega
  | nontree nu fuel n hj na hnu hn nuP fP nP =>
    have eo := D.order_eq hj
    subst eo
    have a := nontree_insert_cost D hj B.edge' nex xv yv na vnd s hs nu hnu fuel scan n hn
    have b : nu * scan ≤ P * scan := Nat.mul_le_mul_right _ nuP
    have c1 : (fuel + 1) * scan ≤ (W + 1) * scan := Nat.mul_le_mul_right _ (by omega)
    have c : (edgeCount C' verts + recSize (KK C' verts O) verts O) * (n + (fuel + 1) * scan) ≤
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (3 + 2 * P + (W + 1) * scan) :=
      Nat.mul_le_mul_left _ (by omega)
    have ol := order_length D vnd
    have d : verts.length ≤ verts.length * (P + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | tree F n lw U rc hl hF hn hlw lwnd lwv FP nP =>
    have a := tree_insert_cost D U vnd s hs rc hl F hF n hn lw hlw lwnd lwv P scan hP
    have b := mR_mono (edgeCount C' verts + recSize (KK C' verts O) verts O) F n scan P W FP nP
    have c : verts.length * (F + 1) ≤ verts.length * (P + 1) := Nat.mul_le_mul_left _ (by omega)
    have d : verts.length ≤ verts.length * (P + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- **Every annotated deletion run from an exact pre-state costs at most `costBound`.** -/
theorem dec_cost_le {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W scan : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : DecCost C C' verts O Oc x y top P W scan s s' k) :
    k ≤ costBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W scan := by
  unfold costBound
  cases r with
  | self _ => omega
  | fwd n _ _ _ _ nP =>
    have a := unpropCost_le s.hdr y x scan n (s.hdr y) s.ms
    have b : n * scan ≤ P * scan := Nat.mul_le_mul_right _ nP
    omega
  | nontree F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel wnd FP nP nuP =>
    have hj := B.nontree nt
    have eo := D.order_eq hj
    subst eo
    have a := nontree_delete_cost D hj B.edge' ex xv yv na vnd s hs rc hl F hF n hn nu hnu H hH wl0
      hx hwl fuel hfuel P scan hP
    have b := mR_mono (edgeCount C' verts + recSize (KK C' verts O) verts O) F n scan P W FP nP
    have b2 : nu * scan ≤ P * scan := Nat.mul_le_mul_right _ nuP
    have c : verts.length * (F + 1) ≤ verts.length * (P + 1) := Nat.mul_le_mul_left _ (by omega)
    have d : verts.length ≤ verts.length * (P + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have w := nodup_length_le wl0 verts wnd hwl
    omega
  | tree F n wl0 fuel t rc hl hF hn hseed hwl hfuel wnd FP nP =>
    have a := tree_delete_cost D ⟨t, B.edge', B.d3 t⟩ (B.topN t) (B.d6 t) vnd s hs rc hl F hF n hn
      wl0 hseed hwl fuel hfuel P scan hP
    have b := mR_mono (edgeCount C' verts + recSize (KK C' verts O) verts O) F n scan P W FP nP
    have c : verts.length * (F + 1) ≤ verts.length * (P + 1) := Nat.mul_le_mul_left _ (by omega)
    have d : verts.length ≤ verts.length * (P + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have w := nodup_length_le wl0 verts wnd hwl
    omega

/-- A Phase-2 run of any candidate set satisfying the static-target hypothesis carries its work. -/
theorem run_costed (D : P3Set C C' verts O Oc) (All : Nat → Prop)
    (hB : ∀ k p, (KK C verts Oc).hdr k = some p → ¬ C'.jungle.Anc p k →
      All p ∧ ∀ c, NcaO C'.jungle c k p → ∀ q, (C'.jungle.Anc q k ∨ C'.jungle.Anc q p) →
        AncO C'.jungle c (some q) → c ≠ some q → All q)
    {l : List Nat} {M : Nat → Option Nat} (run : DetachRun (KK C verts Oc) C'.jungle All l M) :
    ∃ c, DetachRunC (KK C verts Oc) C'.jungle All l M c := by
  have lamC := laminarity C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have acyc := collapse_acyclic C verts D.edgeIn' D.parentIn' D.memOc D.sortc
  have hK0 : ∀ v p, (KK C verts Oc).hdr v = some p → C.jungle.Anc p v ∧ p ≠ v :=
    fun v p hp => ⟨(lamC.1 v p hp).1, (lamC.1 v p hp).2.1⟩
  exact detachRun_costed C.jungle (fun r => m_anc_of_run_by hB acyc hK0 r) run

open Classical in
/-- **Insertion: a run with fuels at most `P` always exists**, `P` bounding both preorders. -/
theorem inc_cost_total (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (yv : y ∈ verts)
    (P W scan : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P) (vnd : verts.Nodup) (s : LState) :
    ∃ s' k, IncCost C C' verts O Oc x y P W scan s s' k := by
  by_cases e : x = y
  · exact ⟨_, _, IncCost.self e⟩
  have yP := hP y yv
  rcases B.shape with hj | U
  · by_cases a : C.jungle.Anc x y
    · exact ⟨_, _, IncCost.fwd _ hj a e (Nat.le_refl _) (Nat.le_of_lt yP)⟩
    · exact ⟨_, _, IncCost.nontree _ 0 P hj a (Nat.le_refl _) hP' (Nat.le_of_lt yP)
        (Nat.zero_le _) (Nat.le_refl _)⟩
  · have R := r1Ctx_of D U
    obtain ⟨l, M, run, hl⟩ := p2_run_exists D _
      (candset_ins_hB U (fun v p e => (R.hdrAnc v p e).1)) (fun v hc => candsetIns_mem_verts D R hc)
    obtain ⟨c, rc⟩ := run_costed D _ (candset_ins_hB U (fun v p e => (R.hdrAnc v p e).1)) run
    exact ⟨_, _, IncCost.tree P 1 (verts.filter fun v => decide (C'.jungle.Anc y v)) U rc hl hP'
      (Nat.le_refl 1) (fun v hv a => List.mem_filter.mpr ⟨hv, decide_eq_true a⟩) (vnd.filter _)
      (fun v hv => (List.mem_filter.mp hv).1) (Nat.le_refl _) (by omega)⟩

open Classical in
/-- **Deletion: a run with fuels at most `P` always exists**, when the jungle spans exactly
`verts`. -/
theorem dec_cost_total {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts)
    (P W scan : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P) (vnd : verts.Nodup) (s : LState) :
    ∃ s' k, DecCost C C' verts O Oc x y top P W scan s s' k := by
  by_cases e : x = y
  · exact ⟨_, _, DecCost.self e⟩
  have yP := hP y yv
  by_cases t : C.jungle.parent y = some x
  · have R := delCtx_of D ⟨t, B.edge', B.d3 t⟩ (B.topN t) (B.d6 t)
    obtain ⟨l, M, run, hl⟩ := p2_run_exists D _ (candset_hB R) (fun v hc => candset_mem_verts D R hc)
    obtain ⟨c, rc⟩ := run_costed D _ (candset_hB R) run
    let wl0 := verts.filter fun v => decide (DelSeed C C' x y top v)
    have hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0 := by
      intro s hs
      refine List.mem_filter.mpr ⟨?_, decide_eq_true hs⟩
      rcases hs with rfl | ⟨a, _⟩
      · exact xv
      · exact desc_mem childIn a yv
    have hwl : ∀ w ∈ wl0, w ∈ verts := fun w hw => (List.mem_filter.mp hw).1
    exact ⟨_, _, DecCost.tree P 1 wl0 _ t rc hl hP' (Nat.le_refl 1) hseed hwl (Nat.le_refl _)
      (vnd.filter _) (Nat.le_refl _) (by omega)⟩
  · have hj := B.nontree t
    by_cases a : C.jungle.Anc x y
    · exact ⟨_, _, DecCost.fwd _ t a e (Nat.le_refl _) (Nat.le_of_lt yP)⟩
    · have eo := D.order_eq hj
      subst eo
      have DS := delSet_of D hj B.edge' ex xv yv a
      have affV : ∀ v, Aff C' x y v → v ∈ verts := fun v av =>
        anc_mem_of_target D.parentIn av.1 xv
      obtain ⟨l, M, run, hl⟩ := p2_run_exists D _ (del_hB DS) affV
      obtain ⟨c, rc⟩ := run_costed D _ (del_hB DS) run
      obtain ⟨H, _, hH⟩ := common_anc C'.jungle x (verts.filter fun v => decide (Aff C' x y v))
        (fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2 |>.1)
      exact ⟨_, _, DecCost.nontree P 1 _ H [x] _ t a rc hl hP' (Nat.le_refl 1) (Nat.le_refl _)
        (fun c ac => hH c (List.mem_filter.mpr ⟨affV c ac, decide_eq_true ac⟩))
        List.mem_cons_self (fun w hw => by rw [List.mem_singleton.mp hw]; exact xv)
        (Nat.le_refl _) (List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩) (Nat.le_refl _)
        (by omega) (Nat.le_of_lt yP)⟩

/-- **The insertion driver, correct and costed.**  From an exact pre-state an annotated run exists,
and every annotated run ends exact and costs at most `costBound`. -/
theorem inc_correct_costed (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (nex : ¬ C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W scan : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (s : LState) (hs : Exact C verts Oc s) :
    (∃ s' k, IncCost C C' verts O Oc x y P W scan s s' k) ∧
    ∀ s' k, IncCost C C' verts O Oc x y P W scan s s' k → Exact C' verts O s' ∧
      k ≤ costBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W scan :=
  ⟨inc_cost_total D B yv P W scan hP hP' vnd s, fun _ _ r =>
    ⟨inc_exact D B nex xv yv s hs r.step, inc_cost_le D B nex xv yv vnd P W scan hP s hs r⟩⟩

/-- **The deletion driver, correct and costed.** -/
theorem dec_correct_costed {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (vnd : verts.Nodup)
    (P W scan : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s) :
    (∃ s' k, DecCost C C' verts O Oc x y top P W scan s s' k) ∧
    ∀ s' k, DecCost C C' verts O Oc x y top P W scan s s' k → Exact C' verts O s' ∧
      k ≤ costBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W scan :=
  ⟨dec_cost_total D B ex xv yv childIn P W scan hP hP' vnd s, fun _ _ r =>
    ⟨dec_exact D B ex xv yv s hs r.step, dec_cost_le D B ex xv yv vnd P W scan hP s hs r⟩⟩

end

end LNF.Irreducible
