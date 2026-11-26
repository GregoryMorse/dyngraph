module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.DispatchCost
public import LNF.Irreducible.PopCostI

public section

/-! L04 (paper claims: `irred:prop:worst`, the back/cross term `(m+R)·(n+R_max)`): the dispatch charged the
records it actually examines, with no free `scan`.

`PopCostI` charges a pop's calls the records stored at each call's entry vertex, provided the walk
never visits that entry.  Here the hypothesis is stated for the header chain (`NC`: no header the
walk visits equals the entry), which is what holds at the real dispatch: a claimed vertex `v` lies
strictly inside `T(g)`, and a record entry `z` stored at `v` lies strictly inside `T(v)`, so neither
is on the chain from the stage `g` upward.

`claimsCostI`/`dispCostI` mirror `claimsCost`/`dispCost` step for step with `popCostI`;
`insCostI` mirrors `insCost` with `propCostI` for the pre-pass walk.  `nontree_insert_costI`: from an
exact pre-state, if every stage stores at most `R_max` records in the pre- and post-state collapse,
the pre-pass and dispatch cost at most `nu·R_max + |O| + (m + R)·(n + (fuel+1)·R_max)`.
Computational model: unit cost per record examined, per stage and per climb step. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The walk from the stage `hh` upward never visits `u` (no header on the chain is `u`). -/
def NC (K : CState) (hh : Option Nat) (u : Nat) : Prop := ∀ p, hh = some p → ¬ Chain K p u

theorem NC.ne {K : CState} {h u : Nat} (c : NC K (some h) u) : h ≠ u :=
  fun e => c h rfl (e ▸ Chain.refl h)

theorem NC.next {K : CState} {h u : Nat} (c : NC K (some h) u) : NC K (K.hdr h) u :=
  fun p hp ch => c h rfl (Chain.step hp ch)

theorem NC.none {K : CState} {u : Nat} : NC K none u := fun _ h => by cases h

/-- A header's own chain from its header never contains it. -/
theorem NC_hdr_self {C : NConf Nat} {K : CState}
    (hd : ∀ v p, K.hdr v = some p → C.jungle.Anc p v ∧ p ≠ v) (v : Nat) : NC K (K.hdr v) v := by
  intro p hp ch
  have a1 := (hd v p hp).1
  have a2 := chain_anc C K (fun v p e => (hd v p e).1) ch
  exact (hd v p hp).2 (ancestor_antisymm' a1 a2)

/-- A vertex strictly inside `T(g)` is not on the chain from `g`. -/
theorem NC_inside {C : NConf Nat} {K : CState}
    (hd : ∀ v p, K.hdr v = some p → C.jungle.Anc p v) {g v : Nat}
    (inside : C.jungle.Anc g v) (ne : v ≠ g) : NC K (some g) v := by
  intro p hp
  have : g = p := Option.some.inj hp
  subst this
  exact chain_not_inside C K hd inside ne

theorem propagate_cntC (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState)
    (v w u : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), NC K hh u →
      cntAt verts (propagate anc K.hdr v w n hh ms).2 u = cntAt verts ms u := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [propagate]
  | succ n ih =>
    intro hh ms hne
    cases hh with
    | none => simp [propagate]
    | some h =>
      have hh : h ≠ u := hne.ne
      unfold propagate
      by_cases a : anc h w = true
      · simp [a]
      · by_cases pr : ms.ent h v w
        · simp [a, pr, cntAt_markIrr]
        · simp only [a, pr, if_false, Bool.false_eq_true]
          rw [ih (K.hdr h) _ hne.next, cntAt_addRecs verts anc ms h v w u hh]

theorem propCostI_leC (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (v w : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState), NC K hh v →
      propCostI verts anc K.hdr v w n hh ms ≤ n * cntAt verts ms v := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [propCostI]
  | succ n ih =>
    intro hh ms hne
    cases hh with
    | none => simp [propCostI]
    | some h =>
      have hh : h ≠ v := hne.ne
      unfold propCostI
      by_cases a : anc h w = true
      · simp [a]
      · by_cases pr : ms.ent h v w
        · simp [a, pr]
        · have := ih (K.hdr h) (addRecs anc ms (markIrr ms h) h v w) hne.next
          rw [cntAt_step verts anc ms h v w hh] at this
          have e : (n + 1) * cntAt verts ms v = n * cntAt verts ms v + cntAt verts ms v :=
            Nat.succ_mul n _
          simp [a, pr]
          omega

theorem propCostI_RmaxC (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (v w : Nat)
    (n : Nat) (hh : Option Nat) (ms : MState) (hne : NC K hh v) (Rmax : Nat)
    (hR : cntAt verts ms v ≤ Rmax) :
    propCostI verts anc K.hdr v w n hh ms ≤ n * Rmax :=
  Nat.le_trans (propCostI_leC verts anc K v w n hh ms hne) (Nat.mul_le_mul_left n hR)

theorem popCostI_leC (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState)
    (head fuel Rmax : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState) (a : Nat),
      (∀ c ∈ L, NC K (some head) c.1 ∧ cntAt verts ms c.1 ≤ Rmax) →
      (L.foldl (fun (acc : Nat × MState) c =>
        (acc.1 + propCostI verts anc K.hdr c.1 c.2 (fuel + 1) (some head) acc.2,
         (propagate anc K.hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (a, ms)).1 ≤
        a + L.length * ((fuel + 1) * Rmax) := by
  intro L
  induction L with
  | nil => intro ms a _; simp
  | cons c L ih =>
    intro ms a H
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hne, hR⟩ := H c (List.mem_cons_self ..)
    have h2 := propCostI_RmaxC verts anc K c.1 c.2 (fuel + 1) (some head) ms hne Rmax hR
    have h1 := ih (propagate anc K.hdr c.1 c.2 (fuel + 1) (some head) ms).2
      (a + propCostI verts anc K.hdr c.1 c.2 (fuel + 1) (some head) ms) (by
        intro c' hc'
        obtain ⟨n', r'⟩ := H c' (List.mem_cons_of_mem _ hc')
        refine ⟨n', ?_⟩
        rw [propagate_cntC verts anc K c.1 c.2 c'.1 (fuel + 1) (some head) ms n']
        exact r')
    rw [Nat.succ_mul]
    omega

theorem popCostI_boundC (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState)
    (head fuel Rmax : Nat) (L : List (Nat × Nat)) (ms : MState)
    (H : ∀ c ∈ L, NC K (some head) c.1 ∧ cntAt verts ms c.1 ≤ Rmax) :
    popCostI verts anc K.hdr head fuel L ms ≤ L.length * ((fuel + 1) * Rmax) := by
  have := popCostI_leC verts anc K head fuel Rmax L ms 0 H
  unfold popCostI
  omega

/-! ### The instrumented dispatch -/

section
variable (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (fuel Rmax lift : Nat)
  (env : Nat → Nat → MState → CollEnv)

/-- `claimsCost` with each pop charged the records stored at its entries (`popCostI`). -/
@[expose] noncomputable def claimsCostI (g : Nat) : List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => lift * grpSize (env g v ms) v +
      popCostI verts anc K.hdr g fuel (callsOf (env g v ms) g v) ms +
      claimsCostI g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)

open Classical in
/-- `dispCost` with `popCostI`. -/
@[expose] noncomputable def dispCostI (A : Nat → Prop) (cl : Nat → List Nat) : List Nat → MState → Nat
  | [], _ => 0
  | g :: L, ms =>
    if A g then
      1 + claimsCostI verts anc K fuel lift env g (cl g) (markHdr ms g) +
        dispCostI A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g))
    else 1 + dispCostI A cl L ms

/-- **The claims of one stage cost at most their call bounds times `lift + (fuel+1)·R_max`.** -/
theorem claimsCostI_le (g : Nat) (F : MState) (B : Nat → Nat) :
    ∀ (L : List Nat) (ms : MState), MLe (insClaim anc K fuel env g L ms) F →
      (∀ v ∈ L, ∀ m, MLe m F → grpSize (env g v m) v ≤ B v) →
      (∀ v ∈ L, ∀ m, MLe m F → ∀ c ∈ callsOf (env g v m) g v,
        NC K (some g) c.1 ∧ cntAt verts m c.1 ≤ Rmax) →
      claimsCostI verts anc K fuel lift env g L ms ≤ (L.map B).sum * (lift + (fuel + 1) * Rmax)
  | [], _, _, _, _ => by simp [claimsCostI]
  | v :: L, ms, le, hB, hC => by
    have le' : MLe (insClaim anc K fuel env g L
        (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)) F := le
    have ih := claimsCostI_le g F B L _ le' (fun u hu => hB u (List.mem_cons_of_mem _ hu))
      (fun u hu => hC u (List.mem_cons_of_mem _ hu))
    have msF : MLe ms F :=
      (runCalls_le anc K g fuel _ ms).trans ((insClaim_le anc K fuel env g L _).trans le')
    have p := popCostI_boundC verts anc K g fuel Rmax (callsOf (env g v ms) g v) ms
      (fun c hc => hC v List.mem_cons_self ms msF c hc)
    have gB := hB v List.mem_cons_self ms msF
    have cl := Nat.le_trans (callsOf_length_le (env g v ms) g v) gB
    have b : (callsOf (env g v ms) g v).length * ((fuel + 1) * Rmax) ≤ B v * ((fuel + 1) * Rmax) :=
      Nat.mul_le_mul_right _ cl
    have b2 : lift * grpSize (env g v ms) v ≤ lift * B v := Nat.mul_le_mul_left _ gB
    generalize (fuel + 1) * Rmax = W at p b ih ⊢
    simp only [claimsCostI, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    rw [Nat.mul_comm (B v) lift]
    rw [Nat.mul_add] at ih
    omega

open Classical in
/-- **The dispatch costs one unit per stage plus its claims' call bounds times one walk's records.** -/
theorem dispCostI_le (A : Nat → Prop) (cl : Nat → List Nat) (F : MState) (B : Nat → Nat) :
    ∀ (L : List Nat) (ms : MState), MLe (insDispatch anc K fuel env A cl L ms) F →
      (∀ g ∈ L, A g → ∀ v ∈ cl g, ∀ m, MLe m F → grpSize (env g v m) v ≤ B v) →
      (∀ g ∈ L, A g → ∀ v ∈ cl g, ∀ m, MLe m F → ∀ c ∈ callsOf (env g v m) g v,
        NC K (some g) c.1 ∧ cntAt verts m c.1 ≤ Rmax) →
      dispCostI verts anc K fuel lift env A cl L ms ≤
        L.length + (((L.filter fun g => decide (A g)).flatMap cl).map B).sum *
          (lift + (fuel + 1) * Rmax)
  | [], _, _, _, _ => by simp [dispCostI]
  | g :: L, ms, le, hB, hC => by
    have hB' : ∀ g' ∈ L, A g' → ∀ v ∈ cl g', ∀ m, MLe m F →
        grpSize (env g' v m) v ≤ B v :=
      fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')
    have hC' : ∀ g' ∈ L, A g' → ∀ v ∈ cl g', ∀ m, MLe m F → ∀ c ∈ callsOf (env g' v m) g' v,
        NC K (some g') c.1 ∧ cntAt verts m c.1 ≤ Rmax :=
      fun g' hg' => hC g' (List.mem_cons_of_mem _ hg')
    by_cases a : A g
    · rw [insDispatch_cons_pos anc K fuel env A cl g L ms a] at le
      have ih := dispCostI_le A cl F B L _ le hB' hC'
      have c := claimsCostI_le verts anc K fuel Rmax lift env g F B (cl g) (markHdr ms g)
        ((insDispatch_le anc K fuel env A cl L _).trans le) (hB g List.mem_cons_self a)
        (hC g List.mem_cons_self a)
      have e : dispCostI verts anc K fuel lift env A cl (g :: L) ms =
          1 + claimsCostI verts anc K fuel lift env g (cl g) (markHdr ms g) +
            dispCostI verts anc K fuel lift env A cl L
              (insClaim anc K fuel env g (cl g) (markHdr ms g)) := by
        simp only [dispCostI, if_pos a]
      rw [e, List.filter_cons_of_pos (by simpa using a), List.flatMap_cons, List.map_append,
        List.sum_append, Nat.add_mul, List.length_cons]
      omega
    · rw [insDispatch_cons_neg anc K fuel env A cl g L ms a] at le
      have ih := dispCostI_le A cl F B L _ le hB' hC'
      have e : dispCostI verts anc K fuel lift env A cl (g :: L) ms =
          1 + dispCostI verts anc K fuel lift env A cl L ms := by
        simp only [dispCostI, if_neg a]
      rw [e, List.filter_cons_of_neg (by simpa using a), List.length_cons]
      omega

end

/-! ### Records stored at a vertex, as `recCount` -/

open Classical in
/-- The records stored at `v` are the entries of its record sources. -/
theorem cntAt_eq_entries (verts : List Nat) (s : MState) (v : Nat) :
    cntAt verts s v = ((recsOf verts s v).map fun p => p.2.length).sum := by
  unfold recsOf
  rw [recsOf_sum]
  unfold cntAt pairs
  rw [List.countP_flatMap]
  congr 1
  apply List.map_congr_left
  intro a _
  simp only [Function.comp_apply, List.countP_map]
  rfl

theorem cntAt_mono (verts : List Nat) {m F : MState} (v : Nat) (le : MLe m F) :
    cntAt verts m v ≤ cntAt verts F v := by
  rw [cntAt_eq_entries, cntAt_eq_entries]
  exact recsOf_entries_mono verts v le

open Classical in
/-- At an exact state the records stored at a vertex number its `recCount` in the collapse. -/
theorem cntAt_exact (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (F : MState) (hF : ∀ k ∈ verts, ∀ e f, F.ent k e f ↔ Records C.edge (C.jungle.Anc k) k f e)
    {v : Nat} (vv : v ∈ verts) :
    cntAt verts F v = recCount (KK C verts O) verts v := by
  rw [cntAt_eq_entries]
  exact entries_exact C verts O edgeIn parentIn memO sort F hF vv

/-! ### The real back/cross insertion, scan-free -/

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

/-- `insCost` charging the records actually examined: the pre-pass walk and the dispatch. -/
@[expose] noncomputable def insCostI (C C' : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y nu fuel n : Nat) (ms0 : MState) : Nat :=
  propCostI verts anc (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0 +
    dispCostI verts anc (KK C' verts O) fuel n (envReal C C' verts O x y n) (Aff C x y)
      (realCl C C' verts O x y n) O (insPre C verts O anc x y nu ms0)

open Classical in
/-- **The back/cross insertion's cost with no free `scan`.**  From an exact pre-state, if every
vertex stores at most `R_max` records in the pre-state and in the post-state collapse, the pre-pass
walk and the real dispatch examine at most `nu · R_max` records in the walk and
`(m + R) · (n + (fuel + 1) · R_max)` in the claims, plus one unit per stage of the order. -/
theorem nontree_insert_costI (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts O s) (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (fuel n : Nat) (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (Rmax : Nat)
    (hRpre : ∀ v ∈ verts, recCount (KK C verts O) verts v ≤ Rmax)
    (hRpost : ∀ v ∈ verts, recCount (KK C' verts O) verts v ≤ Rmax) :
    insCostI C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel n s.ms ≤
      nu * Rmax + O.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (n + (fuel + 1) * Rmax) := by
  have S := insSet_of D hj he xv yv na
  have ex := nontree_insert_case D hj he nex xv yv na s hs nu hnu fuel n hn
  have hF := ex.2.1
  have ond : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have hdPre := (laminarity C verts S.edgeIn S.parentIn S.memO S.sort).1
  have hdPost := (laminarity C' verts S.edgeIn' S.parentIn' S.memO S.sort').1
  -- the pre-pass walk
  have yO : y ∈ verts := yv
  have ms0 : cntAt verts s.ms y ≤ Rmax := by
    obtain ⟨_, h2, _⟩ := hs
    rw [cntAt_exact C verts O S.edgeIn S.parentIn S.memO S.sort s.ms h2 yv]
    exact hRpre y yv
  have p := propCostI_RmaxC verts (Flow.ofConfiguration C verts).anc (KK C verts O) y x nu
    ((KK C verts O).hdr y) s.ms (NC_hdr_self (C := C) (fun v p e => ⟨(hdPre v p e).1,
      (hdPre v p e).2.1⟩) y) Rmax ms0
  let B : Nat → Nat := fun v =>
    (verts.filter fun u => decide (C'.edge u v)).length + recCount (KK C' verts O) verts v
  let F := insRec C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel
    (envReal C C' verts O x y n) (realCl C C' verts O x y n) s.ms
  have cntF : ∀ u ∈ verts, ∀ m, MLe m F → cntAt verts m u ≤ Rmax := by
    intro u uv m le
    exact Nat.le_trans (cntAt_mono verts u le)
      (by rw [cntAt_exact C' verts O S.edgeIn' S.parentIn' S.memO S.sort' F hF uv]; exact hRpost u uv)
  have hB : ∀ g ∈ O, Aff C x y g → ∀ v ∈ realCl C C' verts O x y n g, ∀ m, MLe m F →
      grpSize (envReal C C' verts O x y n g v m) v ≤ B v := by
    intro g _ _ v hv m le
    have mono := recsOf_entries_mono verts v le
    rw [entries_exact C' verts O D.edgeIn D.parentIn D.memO D.sort _ hF (realCl_verts hv)] at mono
    exact Nat.add_le_add_left mono _
  have hC : ∀ g ∈ O, Aff C x y g → ∀ v ∈ realCl C C' verts O x y n g, ∀ m, MLe m F →
      ∀ c ∈ callsOf (envReal C C' verts O x y n g v m) g v,
        NC (KK C' verts O) (some g) c.1 ∧ cntAt verts m c.1 ≤ Rmax := by
    intro g _ ag v hv m le c hc
    have vv : v ∈ verts := realCl_verts hv
    have hgv := (realCl_spec S n hn ag).1 v hv
    have ⟨ga, gne, _⟩ := hdPost v g hgv
    have insv : NC (KK C' verts O) (some g) v :=
      NC_inside (C := C') (fun v p e => (hdPost v p e).1) ga (Ne.symm gne)
    -- the call's entry is the claimed vertex or one of its record entries
    unfold callsOf at hc
    simp only [List.mem_map, List.mem_filter] at hc
    obtain ⟨⟨x', xt, z⟩, ⟨hmem, _⟩, hcz⟩ := hc
    have hz : z = c.1 := by rw [← hcz]
    obtain ⟨⟨Z, hZ, hxt⟩, _, _, _, _⟩ := (mem_loopPredsActual _ v (some g) x' xt z).mp hmem
    simp only [List.mem_cons, envReal] at hZ
    rcases hZ with hZ | hZ
    · have hzv : z = v := (Prod.mk.inj hZ).1
      rw [← hz, hzv]; exact ⟨insv, cntF v vv m le⟩
    · have hr := (mem_recsOfCells verts (m.ent v) z xt).mp ⟨Z, hZ, hxt⟩
      obtain ⟨zv, _, ent⟩ := hr
      have hrec := (hF v vv z xt).mp (le.1 v z xt ent)
      have anc_vz : C'.jungle.Anc v z := hrec.1.1
      have zne : z ≠ v := hrec.2.1
      have anc_gz : C'.jungle.Anc g z := ancestor_trans' ga anc_vz
      have zg : z ≠ g := fun e => gne (ancestor_antisymm' ga (e ▸ anc_vz))
      rw [← hz]
      exact ⟨NC_inside (C := C') (fun v p e => (hdPost v p e).1) anc_gz zg, cntF z zv m le⟩
  have d := dispCostI_le verts (Flow.ofConfiguration C verts).anc (KK C' verts O) fuel Rmax n
    (envReal C C' verts O x y n) (Aff C x y) (realCl C C' verts O x y n) F B O
    (insPre C verts O (Flow.ofConfiguration C verts).anc x y nu s.ms) (MLe.refl _) hB hC
  have cnd : ((O.filter fun g => decide (Aff C x y g)).flatMap (realCl C C' verts O x y n)).Nodup := by
    refine nodup_flatMap_of_disjoint _ _ (ond.filter _) (fun g _ => realCl_nodup vnd n g) ?_
    intro g hg g' hg' v hv hv'
    have ag := of_decide_eq_true (List.mem_filter.mp hg).2
    have ag' := of_decide_eq_true (List.mem_filter.mp hg').2
    have e1 := (realCl_spec S n hn ag).1 v hv
    have e2 := (realCl_spec S n hn ag').1 v hv'
    rw [e1] at e2
    exact Option.some.inj e2
  have csub : ∀ v ∈ (O.filter fun g => decide (Aff C x y g)).flatMap (realCl C C' verts O x y n),
      v ∈ verts := by
    intro v hv
    obtain ⟨g, _, hv⟩ := List.mem_flatMap.mp hv
    exact realCl_verts hv
  have s1 := sum_le_of_nodup_subset B _ verts cnd csub
  have s2 : (verts.map B).sum = edgeCount C' verts + (verts.map (recCount (KK C' verts O) verts)).sum := by
    rw [← sum_pred_edgeCount C' verts]
    exact sum_map_add verts _ _
  have s3 := sum_le_of_nodup_subset (recCount (KK C' verts O) verts) verts O vnd
    (fun v hv => (D.memO v).mpr hv)
  have s4 : (O.map (recCount (KK C' verts O) verts)).sum = recSize (KK C' verts O) verts O := rfl
  have tot : ((((O.filter fun g => decide (Aff C x y g)).flatMap
      (realCl C C' verts O x y n)).map B).sum) ≤ edgeCount C' verts + recSize (KK C' verts O) verts O := by
    omega
  have tot' := Nat.mul_le_mul_right (n + (fuel + 1) * Rmax) tot
  unfold insCostI
  omega

end

end LNF.Irreducible
