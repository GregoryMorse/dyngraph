module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.UpdateCasesTree

public section

/-! **The general LNF update drivers, composed** (`irred:inline:complete_insertion`,
`irred:inline:complete_deletion`, `irred:alg:inc-driver`, `irred:alg:dec-driver`).

The DFS backend first turns the configuration `C` into `C'` (one edge `x → y` inserted or deleted);
its contract is `IncBackend`/`DecBackend` (the edge change, D3/D5 for an adoption, D3/D6 and the
repair top for a tree-edge deletion, an unchanged jungle otherwise).  The driver then classifies the
edge against the pre-state jungle and runs one branch (`IncStep`, `DecStep`):

* self loop: retype `x`;
* forward edge: one record walk from `H[y]`;
* back/cross insertion: the record walk and the dispatch over the affected stages;
* back/back-cross deletion: the record walk, Phases 2-3 over the affected stages, the Phase-4 sweep
  seeded with `x`;
* tree edge: Phases 1-4 of `reparentIrreducibles`.

`inc_exact`/`dec_exact`: every driver run from the exact pre-state ends in the exact post-state.
`inc_total`/`dec_total`: a driver run exists (every branch's run, claim lists, worklists and fuel are
realizable). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The backend contract of an insertion of `x → y`. -/
structure IncBackend (C C' : NConf Nat) (x y : Nat) : Prop where
  edge' : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b
  shape : C'.jungle = C.jungle ∨ InsUpdate C C' x y
  self : x = y → C'.jungle = C.jungle

/-- The backend contract of a deletion of `x → y`; `top` is the repair top of a tree-edge deletion. -/
structure DecBackend (C C' : NConf Nat) (x y : Nat) (top : Option Nat) : Prop where
  edge' : ∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b
  nontree : C.jungle.parent y ≠ some x → C'.jungle = C.jungle
  d3 : C.jungle.parent y = some x → ∀ u, ¬ C.jungle.Anc y u →
    C'.jungle.parent u = C.jungle.parent u
  topN : C.jungle.parent y = some x → NcaO C'.jungle top x y
  d6 : C.jungle.parent y = some x → ∀ u, C'.jungle.parent u ≠ C.jungle.parent u →
    AncO C'.jungle top (some u)

/-- One run of the insertion driver from the maintained state `s`. -/
inductive IncStep (C C' : NConf Nat) (verts O Oc : List Nat) (x y : Nat) (s : LState) :
    LState → Prop
  | self : x = y → IncStep C C' verts O Oc x y s ⟨s.hdr, selfRetype s.ms x .nonheader .self⟩
  | fwd (n : Nat) : C'.jungle = C.jungle → C.jungle.Anc x y → x ≠ y →
      prk C.jungle verts y ≤ n →
      IncStep C C' verts O Oc x y s
        ⟨s.hdr, (propagate (Flow.ofConfiguration C verts).anc s.hdr y x n (s.hdr y) s.ms).2⟩
  | nontree (nu fuel n : Nat) : C'.jungle = C.jungle → ¬ C.jungle.Anc x y →
      prk C.jungle verts y ≤ nu → (∀ w ∈ verts, prk C'.jungle verts w < n) →
      IncStep C C' verts O Oc x y s ⟨(dfoldReal C C' verts Oc x y n Oc).2,
        insRec C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel
          (envReal C C' verts Oc x y n) (realCl C C' verts Oc x y n) s.ms⟩
  | tree {l : List Nat} {M : Nat → Option Nat} (F n : Nat) (lw : List Nat) :
      InsUpdate C C' x y →
      DetachRun (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M →
      (∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n →
      (∀ v ∈ verts, C'.jungle.Anc y v → v ∈ lw) →
      IncStep C C' verts O Oc x y s
        ⟨onVerts verts (regSweep C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M
          (fun _ => True) F lw),
         delState C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
          (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F s.ms⟩

/-- One run of the deletion driver from the maintained state `s`. -/
inductive DecStep (C C' : NConf Nat) (verts O Oc : List Nat) (x y : Nat) (top : Option Nat)
    (s : LState) : LState → Prop
  | self : x = y → DecStep C C' verts O Oc x y top s ⟨s.hdr, selfRetype s.ms x .self .nonheader⟩
  | fwd (n : Nat) : C.jungle.parent y ≠ some x → C.jungle.Anc x y → x ≠ y →
      prk C.jungle verts y ≤ n →
      DecStep C C' verts O Oc x y top s ⟨s.hdr, unpropagate s.hdr y x n (s.hdr y) s.ms⟩
  | nontree {l : List Nat} {M : Nat → Option Nat} (F n nu H : Nat) (wl0 : List Nat) (fuel : Nat) :
      C.jungle.parent y ≠ some x → ¬ C.jungle.Anc x y →
      DetachRun (KK C verts Oc) C'.jungle (Aff C' x y) l M → (∀ v, Aff C' x y v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n → prk C.jungle verts y ≤ nu →
      (∀ c, Aff C' x y c → C'.jungle.Anc H c) → x ∈ wl0 → (∀ w ∈ wl0, w ∈ verts) →
      verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel →
      DecStep C C' verts O Oc x y top s
        ⟨onVerts verts (regSweep C C' verts Oc Oc (Aff C' x y) M (fun _ => True) F
          (ntVisited C' verts H
            (ntState C C' verts Oc x y M (popList C C' verts Oc (Aff C' x y) M F) n F nu s.ms)
            fuel wl0)),
         ntState C C' verts Oc x y M (popList C C' verts Oc (Aff C' x y) M F) n F nu s.ms⟩
  | tree {l : List Nat} {M : Nat → Option Nat} (F n : Nat) (wl0 : List Nat) (fuel : Nat) :
      C.jungle.parent y = some x →
      DetachRun (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M →
      (∀ v, delCand C C' verts Oc y top v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n →
      (∀ s, DelSeed C C' x y top s → s ∈ wl0) → (∀ w ∈ wl0, w ∈ verts) →
      verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel →
      DecStep C C' verts O Oc x y top s
        ⟨onVerts verts (regSweep C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
          (delVisited C' verts top
            (delState C C' verts O Oc (delCand C C' verts Oc y top) M
              (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms) fuel wl0)),
         delState C C' verts O Oc (delCand C C' verts Oc y top) M
          (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms⟩

/-! ### Helpers -/

/-- Two lists ordered by the same asymmetric relation with the same members are equal. -/
theorem pairwise_eq_of_mem {r : Nat → Nat → Prop} (asymm : ∀ a b, r a b → ¬ r b a) :
    ∀ (l1 l2 : List Nat), l1.Pairwise r → l2.Pairwise r → (∀ a, a ∈ l1 ↔ a ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, h => absurd ((h a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t1, b :: t2, p1, p2, h => by
    have ab : a = b := by
      rcases List.mem_cons.mp ((h a).mp List.mem_cons_self) with e | m
      · exact e
      · have rba := List.rel_of_pairwise_cons p2 m
        rcases List.mem_cons.mp ((h b).mpr List.mem_cons_self) with e' | m'
        · exact e'.symm
        · exact absurd (List.rel_of_pairwise_cons p1 m') (asymm b a rba)
    subst ab
    have irr : ∀ c, ¬ r c c := fun c rc => asymm c c rc rc
    congr 1
    refine pairwise_eq_of_mem asymm t1 t2 p1.of_cons p2.of_cons fun c => ⟨fun m => ?_, fun m => ?_⟩
    · rcases List.mem_cons.mp ((h c).mp (List.mem_cons_of_mem _ m)) with e | m2
      · subst e; exact absurd (List.rel_of_pairwise_cons p1 m) (irr _)
      · exact m2
    · rcases List.mem_cons.mp ((h c).mpr (List.mem_cons_of_mem _ m)) with e | m2
      · subst e; exact absurd (List.rel_of_pairwise_cons p2 m) (irr _)
      · exact m2

/-- A finite list has a strict upper bound under any measure. -/
theorem bound_exists (f : Nat → Nat) : ∀ (l : List Nat), ∃ n, ∀ w ∈ l, f w < n
  | [] => ⟨0, fun _ h => absurd h List.not_mem_nil⟩
  | a :: t => by
    obtain ⟨n, hn⟩ := bound_exists f t
    refine ⟨max (f a + 1) n, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with e | m
    · subst e; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hn w m) (Nat.le_max_right _ _)

/-- Descendants of `verts` stay in `verts` when every child of a vertex of `verts` is one. -/
theorem desc_mem {J : NJungle Nat} {verts : List Nat}
    (childIn : ∀ u p, J.parent u = some p → p ∈ verts → u ∈ verts) {a b : Nat}
    (path : J.Anc a b) : a ∈ verts → b ∈ verts := by
  induction path with
  | refl => exact id
  | @tail p q _ edge ih => exact fun ha => childIn q p edge (ih ha)

/-- Finitely many ancestors of one vertex have a common ancestor among them (or the vertex). -/
theorem common_anc (J : NJungle Nat) (x : Nat) :
    ∀ (L : List Nat), (∀ c ∈ L, J.Anc c x) → ∃ H, J.Anc H x ∧ ∀ c ∈ L, J.Anc H c
  | [], _ => ⟨x, ancestor_refl' J x, fun _ h => absurd h List.not_mem_nil⟩
  | c :: t, hL => by
    obtain ⟨H, hx, hH⟩ := common_anc J x t (fun d hd => hL d (List.mem_cons_of_mem _ hd))
    have cx := hL c List.mem_cons_self
    rcases anc_comparable J cx hx with ch | hc
    · refine ⟨c, cx, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with e | m
      · subst e; exact ancestor_refl' J _
      · exact ancestor_trans' ch (hH d m)
    · refine ⟨H, hx, fun d hd => ?_⟩
      rcases List.mem_cons.mp hd with e | m
      · subst e; exact hc
      · exact hH d m

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- Same jungle: the pre- and post-state loop orders coincide. -/
theorem P3Set.order_eq (D : P3Set C C' verts O Oc) (hj : C'.jungle = C.jungle) : O = Oc := by
  have s := D.sort
  rw [hj] at s
  exact pairwise_eq_of_mem (fun a b h1 h2 => Nat.lt_asymm h1 h2) O Oc s D.sortc
    fun a => (D.memO a).trans (D.memOc a).symm

/-! ### Exactness of every driver run -/

/-- **Insertion: every run of the general driver from the exact pre-state ends exact.** -/
theorem inc_exact (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (s : LState) (hs : Exact C verts Oc s) {s' : LState}
    (st : IncStep C C' verts O Oc x y s s') : Exact C' verts O s' := by
  cases st with
  | self e =>
    have hj := B.self e
    have eo := D.order_eq hj
    subst eo
    subst e
    exact self_insert_case D hj B.edge' nex s hs
  | fwd n hj fwd xy hn =>
    have eo := D.order_eq hj
    subst eo
    exact fwd_insert_case D hj B.edge' fwd xy yv s hs n hn
  | nontree nu fuel n hj na hnu hn =>
    have eo := D.order_eq hj
    subst eo
    exact nontree_insert_case D hj B.edge' nex xv yv na s hs nu hnu fuel n hn
  | tree F n lw U run hl hF hn hlw =>
    exact tree_insert_case D U s hs run hl F hF n hn lw hlw

/-- **Deletion: every run of the general driver from the exact pre-state ends exact.** -/
theorem dec_exact {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} (st : DecStep C C' verts O Oc x y top s s') : Exact C' verts O s' := by
  cases st with
  | self e =>
    subst e
    have nt : C.jungle.parent x ≠ some x := by
      intro h
      have := C.jungle.parent_strict x
      rw [h] at this
      exact Nat.lt_irrefl _ this
    have hj := B.nontree nt
    have eo := D.order_eq hj
    subst eo
    exact self_delete_case D hj B.edge' ex s hs
  | fwd n nt fwd xy hn =>
    have hj := B.nontree nt
    have eo := D.order_eq hj
    subst eo
    exact fwd_delete_case D hj B.edge' fwd xy nt ex yv s hs n hn
  | nontree F n nu H wl0 fuel nt na run hl hF hn hnu hH hx hwl hfuel =>
    have hj := B.nontree nt
    have eo := D.order_eq hj
    subst eo
    exact nontree_delete_case D hj B.edge' ex xv yv na s hs run hl F hF n hn nu hnu H hH wl0 hx hwl
      fuel hfuel
  | tree F n wl0 fuel t run hl hF hn hseed hwl hfuel =>
    exact tree_delete_case D ⟨t, B.edge', B.d3 t⟩ (B.topN t) (B.d6 t) s hs run hl F hF n hn wl0
      hseed hwl fuel hfuel

/-! ### Every driver run is realizable -/

/-- **Insertion: the driver always has a run.** -/
theorem inc_total (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (s : LState) :
    ∃ s', IncStep C C' verts O Oc x y s s' := by
  classical
  by_cases e : x = y
  · exact ⟨_, IncStep.self e⟩
  obtain ⟨F, hF⟩ := bound_exists (fun w => prk C'.jungle verts w) verts
  rcases B.shape with hj | U
  · by_cases a : C.jungle.Anc x y
    · exact ⟨_, IncStep.fwd _ hj a e (Nat.le_refl _)⟩
    · exact ⟨_, IncStep.nontree _ 0 F hj a (Nat.le_refl _) hF⟩
  · obtain ⟨l, M, run, hl⟩ := p2_run_exists D _
      (candset_ins_hB U (fun v p e => ((r1Ctx_of D U).hdrAnc v p e).1))
      (fun v hc => candsetIns_mem_verts D (r1Ctx_of D U) hc)
    exact ⟨_, IncStep.tree F 1 verts U run hl hF (Nat.le_refl 1) (fun v hv _ => hv)⟩

/-- **Deletion: the driver always has a run**, when every child of a vertex of `verts` is in `verts`
(the jungle spans exactly the graph's vertices). -/
theorem dec_total {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (s : LState) :
    ∃ s', DecStep C C' verts O Oc x y top s s' := by
  classical
  by_cases e : x = y
  · exact ⟨_, DecStep.self e⟩
  obtain ⟨F, hF⟩ := bound_exists (fun w => prk C'.jungle verts w) verts
  by_cases t : C.jungle.parent y = some x
  · have R := delCtx_of D ⟨t, B.edge', B.d3 t⟩ (B.topN t) (B.d6 t)
    obtain ⟨l, M, run, hl⟩ := p2_run_exists D _ (candset_hB R) (fun v hc => candset_mem_verts D R hc)
    let wl0 := x :: verts.filter fun v => decide (C.jungle.Anc y v ∧ AncO C'.jungle top (some v))
    have hseed : ∀ s, DelSeed C C' x y top s → s ∈ wl0 := by
      rintro s (rfl | ⟨a, b⟩)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨desc_mem childIn a yv, decide_eq_true ⟨a, b⟩⟩)
    have hwl : ∀ w ∈ wl0, w ∈ verts := by
      intro w hw
      rcases List.mem_cons.mp hw with q | m
      · rw [q]; exact xv
      · exact (List.mem_filter.mp m).1
    exact ⟨_, DecStep.tree F 1 wl0 _ t run hl hF (Nat.le_refl 1) hseed hwl (Nat.le_refl _)⟩
  · have hj := B.nontree t
    by_cases a : C.jungle.Anc x y
    · exact ⟨_, DecStep.fwd _ t a e (Nat.le_refl _)⟩
    · have eo := D.order_eq hj
      subst eo
      have DS := delSet_of D hj B.edge' ex xv yv a
      have affV : ∀ v, Aff C' x y v → v ∈ verts := fun v av =>
        anc_mem_of_target D.parentIn av.1 xv
      obtain ⟨l, M, run, hl⟩ := p2_run_exists D _ (del_hB DS) affV
      obtain ⟨H, _, hH⟩ := common_anc C'.jungle x (verts.filter fun v => decide (Aff C' x y v))
        (fun c hc => of_decide_eq_true (List.mem_filter.mp hc).2 |>.1)
      exact ⟨_, DecStep.nontree F 1 _ H [x] _ t a run hl hF (Nat.le_refl 1) (Nat.le_refl _)
        (fun c ac => hH c (List.mem_filter.mpr ⟨affV c ac, decide_eq_true ac⟩))
        List.mem_cons_self (fun w hw => by rw [List.mem_singleton.mp hw]; exact xv)
        (Nat.le_refl _)⟩

end

end LNF.Irreducible
