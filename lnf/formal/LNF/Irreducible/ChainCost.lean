module

public import LNF.Irreducible.ScanFreeCost
public import LNF.Irreducible.CostParts

public section

/-! The header-chain steps of the record walks (`irred:inline:per_term_cost` term `X_chain`,
`irred:prop:worst`).

The instrumented charges `propCostI`, `unpropCostI` and the Phase-3 pair walks count the *records*
a walk examines (`X_rec`).  A walk also climbs one header-chain stage at every stage where it writes
(`propagate`) or rewrites (`unpropagate`); those unit steps are `X_chain`.  This file counts them with
the same state threading as the record charges:

* `chainSteps` (`CostParts`), `unpropSteps`: one walk;
* `pairsChainI`, `popRecChainI`, `stageChainI`, `p3ChainI`, `delChain3I`: the pair walks of Phase 3;
* `popChainI`, `claimsChainI`, `dispChainI`, `insChainI`: the walks of the back/cross insertion's
  pre-pass and dispatch.

Bounds.  The `scan`-form walk cost charges `scan` per writing stage, so records plus steps of a walk
are at most its `scan`-form cost with `scan = R_max + 1` (`walk_le_scan1`, `unprop_le_scan1`, and
the Phase-3 layers up to `delCost3_le_scan1`).  The dispatch's steps are at most one walk's fuel
`fuel + 1` per call, and the calls of a claim number at most its group size, so
`insChainI ≤ nu + (m + R)(fuel + 1)` (`nontree_insert_chainI`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### One walk -/

/-- **Records plus header-chain steps of a propagation walk** are at most the `scan`-form cost with
`scan = R_max + 1`. -/
theorem walk_le_scan1 (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w Rmax : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState),
      (∀ r ∈ propObs verts anc hdr v w n hh ms, r ≤ Rmax) →
      propCostI verts anc hdr v w n hh ms + chainSteps anc hdr v w n hh ms ≤
        propCost anc hdr v w (Rmax + 1) n hh ms := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [propCostI, propCost, chainSteps]
  | succ n ih =>
    intro hh ms hb
    cases hh with
    | none => simp [propCostI, propCost, chainSteps]
    | some h =>
      by_cases a : anc h w = true
      · simp [propCostI, propCost, chainSteps, a]
      · by_cases pr : ms.ent h v w
        · simp [propCostI, propCost, chainSteps, a, pr]
        · have h1 : cntAt verts ms v ≤ Rmax := hb _ (by simp [propObs, a, pr])
          have := ih (hdr h) (addRecs anc ms (markIrr ms h) h v w)
            (fun r hr => hb r (by simp [propObs, a, pr, hr]))
          simp only [propCostI, propCost, chainSteps, a, pr, if_false, Bool.false_eq_true]
          omega

open Classical in
/-- The levels a record-only walk `unpropagate` rewrites, one unit each. -/
@[expose] noncomputable def unpropSteps (hdr : Nat → Option Nat) (v w : Nat) :
    Nat → Option Nat → MState → Nat
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some h, ms =>
    if ∃ e f, ms.ent h e f then
      1 + unpropSteps hdr v w n (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
    else 0

/-- **Records plus steps of a record-only walk** are at most its `scan`-form cost with
`scan = R_max + 1`. -/
theorem unprop_le_scan1 (verts : List Nat) (hdr : Nat → Option Nat) (v w Rmax : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState),
      (∀ r ∈ unpropObs verts hdr v w n hh ms, r ≤ Rmax) →
      unpropCostI verts hdr v w n hh ms + unpropSteps hdr v w n hh ms ≤
        unpropCost hdr v w (Rmax + 1) n hh ms := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [unpropCostI, unpropCost, unpropSteps]
  | succ n ih =>
    intro hh ms hb
    cases hh with
    | none => simp [unpropCostI, unpropCost, unpropSteps]
    | some h =>
      by_cases c : ∃ e f, ms.ent h e f
      · have h1 : cntAt verts ms h ≤ Rmax := hb _ (by simp [unpropObs, c])
        have := ih (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
          (fun r hr => hb r (by simp [unpropObs, c, hr]))
        simp only [unpropCostI, unpropCost, unpropSteps, if_pos c]
        omega
      · simp [unpropCostI, unpropCost, unpropSteps, c]

/-! ### Phase 3 -/

open Classical in
/-- The header-chain steps of one scanned pair's walk. -/
@[expose] noncomputable def pairChainI (C' : NConf Nat) (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat)
    (ms : MState) (p : Nat × Nat) : Nat :=
  if C'.jungle.Anc h (lf p.1) then 0 else chainSteps (ancB C') hdr p.2 p.1 n (some h) ms

@[expose] noncomputable def pairsChainI (C' : NConf Nat) (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) :
    List (Nat × Nat) → MState → Nat
  | [], _ => 0
  | p :: L, ms => pairChainI C' hdr lf n h ms p + pairsChainI C' hdr lf n h L (pairStep C' hdr lf n h ms p)

@[expose] noncomputable def popRecChainI (C' : NConf Nat) (verts : List Nat) (hdr : Nat → Option Nat)
    (lf : Nat → Nat) (n h v : Nat) (ms : MState) : Nat :=
  pairsChainI C' hdr lf n h (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms)

@[expose] noncomputable def stageChainI (C' : NConf Nat) (verts : List Nat) (hdr : Nat → Option Nat)
    (lf : Nat → Nat) (n h : Nat) : List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => popRecChainI C' verts hdr lf n h v ms +
      stageChainI C' verts hdr lf n h L (popRec C' verts hdr lf n h v ms)

open Classical in
@[expose] noncomputable def p3ChainI (C' : NConf Nat) (verts : List Nat) (All : Nat → Prop)
    (hdrOf : List Nat → Nat → Option Nat) (lfOf : List Nat → Nat → Nat → Nat)
    (clOf : List Nat → Nat → List Nat) (n : Nat) : List Nat → List Nat → MState → Nat
  | _, [], _ => 0
  | done, h :: r, ms =>
    (if All h then stageChainI C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else 0) +
      p3ChainI C' verts All hdrOf lfOf clOf n (done ++ [h]) r
        (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)

section
variable (C' : NConf Nat) (verts : List Nat)

theorem pairs_le_scan1 (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h Rmax : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState),
      (∀ r ∈ pairsObs C' verts hdr lf n h L ms, r ≤ Rmax) →
      pairsCostI C' verts hdr lf n h L ms + pairsChainI C' hdr lf n h L ms ≤
        pairsCost C' hdr lf n h (Rmax + 1) L ms
  | [], _, _ => by simp [pairsCostI, pairsChainI, pairsCost]
  | p :: L, ms, hb => by
    classical
    have ih := pairs_le_scan1 hdr lf n h Rmax L (pairStep C' hdr lf n h ms p)
      (fun r hr => hb r (by simp [pairsObs, hr]))
    have hp : pairCostI C' verts hdr lf n h ms p + pairChainI C' hdr lf n h ms p ≤
        pairCost C' hdr lf n h (Rmax + 1) ms p := by
      unfold pairCostI pairChainI pairCost
      by_cases a : C'.jungle.Anc h (lf p.1)
      · simp [a]
      · simp only [if_neg a]
        exact walk_le_scan1 verts _ hdr p.2 p.1 Rmax n _ ms
          (fun r hr => hb r (by simp [pairsObs, pairObs, a, hr]))
    simp only [pairsCostI, pairsChainI, pairsCost]
    omega

theorem stage_le_scan1 (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift Rmax : Nat) :
    ∀ (L : List Nat) (ms : MState),
      (∀ r ∈ stageObs C' verts hdr lf n h L ms, r ≤ Rmax) →
      stageCostI C' verts hdr lf n h lift L ms + stageChainI C' verts hdr lf n h L ms ≤
        stageCost C' verts hdr lf n h (Rmax + 1) lift L ms
  | [], _, _ => by simp [stageCostI, stageChainI, stageCost]
  | v :: L, ms, hb => by
    have ih := stage_le_scan1 hdr lf n h lift Rmax L (popRec C' verts hdr lf n h v ms)
      (fun r hr => hb r (by simp [stageObs, hr]))
    have hp := pairs_le_scan1 C' verts hdr lf n h Rmax
      (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms)
      (fun r hr => hb r (by simp [stageObs, popRecObs, hr]))
    simp only [stageCostI, stageChainI, stageCost, popRecCostI, popRecChainI, popRecCost]
    omega

open Classical in
theorem p3_le_scan1 (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n lift Rmax : Nat) :
    ∀ (done r : List Nat) (ms : MState),
      (∀ x ∈ p3Obs C' verts All hdrOf lfOf clOf n done r ms, x ≤ Rmax) →
      p3CostI C' verts All hdrOf lfOf clOf n lift done r ms +
          p3ChainI C' verts All hdrOf lfOf clOf n done r ms ≤
        p3Cost C' verts All hdrOf lfOf clOf n (Rmax + 1) lift done r ms
  | _, [], _, _ => by simp [p3CostI, p3ChainI, p3Cost]
  | done, h :: r, ms, hb => by
    have ih := p3_le_scan1 All hdrOf lfOf clOf n lift Rmax (done ++ [h]) r
      (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)
      (fun x hx => hb x (by simp [p3Obs, hx]))
    by_cases a : All h
    · have hs := stage_le_scan1 C' verts (hdrOf done) (lfOf done h) n h lift Rmax (clOf done h) ms
        (fun x hx => hb x (by simp [p3Obs, a, hx]))
      simp only [p3CostI, p3ChainI, p3Cost, if_pos a] at ih hs ⊢
      omega
    · simp only [p3CostI, p3ChainI, p3Cost, if_neg a] at ih ⊢
      omega

end

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- The header-chain steps of the pair walks of Phase 3 (same run as `delCost3I`). -/
noncomputable abbrev delChain3I (C C' : NConf Nat) (verts O Oc : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F : Nat) (ms0 : MState) : Nat :=
  p3ChainI C' verts All (fun done => mixMap C C' verts Oc done All M)
    (fun done h => p3Lift C C' verts Oc done All M h F F) clOf n [] O
    (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))

/-- **Phase 3, records plus steps**, is at most its `scan`-form cost with `scan = R_max + 1`. -/
theorem delCost3_le_scan1 (All : Nat → Prop) (M : Nat → Option Nat)
    (clOf : List Nat → Nat → List Nat) (n F Rmax : Nat) (ms0 : MState)
    (hb : ∀ r ∈ delObs3 C C' verts O Oc All M clOf n F ms0, r ≤ Rmax) :
    delCost3I C C' verts O Oc All M clOf n F ms0 + delChain3I C C' verts O Oc All M clOf n F ms0 ≤
      delCost3 C C' verts O Oc All M clOf n F (Rmax + 1) ms0 :=
  p3_le_scan1 C' verts All _ _ clOf n F Rmax [] O _ hb

end

/-! ### The back/cross insertion's dispatch -/

/-- The header-chain steps of the calls of one pop (same state threading as `popCostI`). -/
@[expose] noncomputable def popChainI (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (head fuel : Nat)
    (L : List (Nat × Nat)) (ms : MState) : Nat :=
  (L.foldl (fun (acc : Nat × MState) c =>
    (acc.1 + chainSteps anc hdr c.1 c.2 (fuel + 1) (some head) acc.2,
     (propagate anc hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (0, ms)).1

theorem popChainI_fold_le (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (head fuel : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState) (a : Nat),
      (L.foldl (fun (acc : Nat × MState) c =>
        (acc.1 + chainSteps anc hdr c.1 c.2 (fuel + 1) (some head) acc.2,
         (propagate anc hdr c.1 c.2 (fuel + 1) (some head) acc.2).2)) (a, ms)).1 ≤
        a + L.length * (fuel + 1) := by
  intro L
  induction L with
  | nil => intro ms a; simp
  | cons c L ih =>
    intro ms a
    simp only [List.foldl_cons, List.length_cons]
    have h2 := chainSteps_le anc hdr c.1 c.2 (fuel + 1) (some head) ms
    have h1 := ih (propagate anc hdr c.1 c.2 (fuel + 1) (some head) ms).2
      (a + chainSteps anc hdr c.1 c.2 (fuel + 1) (some head) ms)
    rw [Nat.succ_mul]
    omega

/-- **A pop's walks climb at most `fuel + 1` stages per call.** -/
theorem popChainI_le (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat) (head fuel : Nat)
    (L : List (Nat × Nat)) (ms : MState) : popChainI anc hdr head fuel L ms ≤ L.length * (fuel + 1) := by
  have := popChainI_fold_le anc hdr head fuel L ms 0
  unfold popChainI
  omega

section
variable (anc : Nat → Nat → Bool) (K : CState) (fuel : Nat) (env : Nat → Nat → MState → CollEnv)

/-- The steps of the walks of one stage's claims (same threading as `claimsCostI`). -/
@[expose] noncomputable def claimsChainI (g : Nat) : List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => popChainI anc K.hdr g fuel (callsOf (env g v ms) g v) ms +
      claimsChainI g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)

open Classical in
/-- The steps of the dispatch's walks (same threading as `dispCostI`). -/
@[expose] noncomputable def dispChainI (A : Nat → Prop) (cl : Nat → List Nat) : List Nat → MState → Nat
  | [], _ => 0
  | g :: L, ms =>
    if A g then
      claimsChainI anc K fuel env g (cl g) (markHdr ms g) +
        dispChainI A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g))
    else dispChainI A cl L ms

/-- **The claims of one stage climb at most their call bounds times `fuel + 1`.** -/
theorem claimsChainI_le (g : Nat) (F : MState) (B : Nat → Nat) :
    ∀ (L : List Nat) (ms : MState), MLe (insClaim anc K fuel env g L ms) F →
      (∀ v ∈ L, ∀ m, MLe m F → grpSize (env g v m) v ≤ B v) →
      claimsChainI anc K fuel env g L ms ≤ (L.map B).sum * (fuel + 1)
  | [], _, _, _ => by simp [claimsChainI]
  | v :: L, ms, le, hB => by
    have le' : MLe (insClaim anc K fuel env g L
        (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)) F := le
    have ih := claimsChainI_le g F B L _ le' (fun u hu => hB u (List.mem_cons_of_mem _ hu))
    have msF : MLe ms F :=
      (runCalls_le anc K g fuel _ ms).trans ((insClaim_le anc K fuel env g L _).trans le')
    have p := popChainI_le anc K.hdr g fuel (callsOf (env g v ms) g v) ms
    have gB := hB v List.mem_cons_self ms msF
    have cl := Nat.le_trans (callsOf_length_le (env g v ms) g v) gB
    have b : (callsOf (env g v ms) g v).length * (fuel + 1) ≤ B v * (fuel + 1) :=
      Nat.mul_le_mul_right _ cl
    generalize fuel + 1 = W at p b ih ⊢
    simp only [claimsChainI, List.map_cons, List.sum_cons, Nat.add_mul]
    omega

open Classical in
/-- **The dispatch's walks climb at most the claims' call bounds times `fuel + 1`.** -/
theorem dispChainI_le (A : Nat → Prop) (cl : Nat → List Nat) (F : MState) (B : Nat → Nat) :
    ∀ (L : List Nat) (ms : MState), MLe (insDispatch anc K fuel env A cl L ms) F →
      (∀ g ∈ L, A g → ∀ v ∈ cl g, ∀ m, MLe m F → grpSize (env g v m) v ≤ B v) →
      dispChainI anc K fuel env A cl L ms ≤
        (((L.filter fun g => decide (A g)).flatMap cl).map B).sum * (fuel + 1)
  | [], _, _, _ => by simp [dispChainI]
  | g :: L, ms, le, hB => by
    have hB' : ∀ g' ∈ L, A g' → ∀ v ∈ cl g', ∀ m, MLe m F →
        grpSize (env g' v m) v ≤ B v :=
      fun g' hg' => hB g' (List.mem_cons_of_mem _ hg')
    by_cases a : A g
    · rw [insDispatch_cons_pos anc K fuel env A cl g L ms a] at le
      have ih := dispChainI_le A cl F B L _ le hB'
      have c := claimsChainI_le anc K fuel env g F B (cl g) (markHdr ms g)
        ((insDispatch_le anc K fuel env A cl L _).trans le) (hB g List.mem_cons_self a)
      have e : dispChainI anc K fuel env A cl (g :: L) ms =
          claimsChainI anc K fuel env g (cl g) (markHdr ms g) +
            dispChainI anc K fuel env A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g)) := by
        simp only [dispChainI, if_pos a]
      rw [e, List.filter_cons_of_pos (by simpa using a), List.flatMap_cons, List.map_append,
        List.sum_append, Nat.add_mul]
      omega
    · rw [insDispatch_cons_neg anc K fuel env A cl g L ms a] at le
      have ih := dispChainI_le A cl F B L _ le hB'
      have e : dispChainI anc K fuel env A cl (g :: L) ms = dispChainI anc K fuel env A cl L ms := by
        simp only [dispChainI, if_neg a]
      rw [e, List.filter_cons_of_neg (by simpa using a)]
      exact ih

end

/-- The header-chain steps of the back/cross insertion: the pre-pass walk and the dispatch's walks. -/
@[expose] noncomputable def insChainI (C C' : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y nu fuel n : Nat) (ms0 : MState) : Nat :=
  chainSteps anc (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0 +
    dispChainI anc (KK C' verts O) fuel (envReal C C' verts O x y n) (Aff C x y)
      (realCl C C' verts O x y n) O (insPre C verts O anc x y nu ms0)

section
variable {C C' : NConf Nat} {verts O : List Nat} {x y : Nat}

open Classical in
/-- **The back/cross insertion's walks climb at most `nu + (m + R)(fuel + 1)` stages.** -/
theorem nontree_insert_chainI (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts O s) (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (fuel n : Nat) (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) :
    insChainI C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel n s.ms ≤
      nu + (edgeCount C' verts + recSize (KK C' verts O) verts O) * (fuel + 1) := by
  have S := insSet_of D hj he xv yv na
  have ex := nontree_insert_case D hj he nex xv yv na s hs nu hnu fuel n hn
  have hF := ex.2.1
  have ond : O.Nodup := D.sort.imp (fun {a b} lt e => by subst e; exact Nat.lt_irrefl _ lt)
  have p := chainSteps_le (Flow.ofConfiguration C verts).anc (KK C verts O).hdr y x nu
    ((KK C verts O).hdr y) s.ms
  let B : Nat → Nat := fun v =>
    (verts.filter fun u => decide (C'.edge u v)).length + recCount (KK C' verts O) verts v
  let F := insRec C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel
    (envReal C C' verts O x y n) (realCl C C' verts O x y n) s.ms
  have hB : ∀ g ∈ O, Aff C x y g → ∀ v ∈ realCl C C' verts O x y n g, ∀ m, MLe m F →
      grpSize (envReal C C' verts O x y n g v m) v ≤ B v := by
    intro g _ _ v hv m le
    have mono := recsOf_entries_mono verts v le
    rw [entries_exact C' verts O D.edgeIn D.parentIn D.memO D.sort _ hF (realCl_verts hv)] at mono
    exact Nat.add_le_add_left mono _
  have d := dispChainI_le (Flow.ofConfiguration C verts).anc (KK C' verts O) fuel
    (envReal C C' verts O x y n) (Aff C x y) (realCl C C' verts O x y n) F B O
    (insPre C verts O (Flow.ofConfiguration C verts).anc x y nu s.ms) (MLe.refl _) hB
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
  have tot' := Nat.mul_le_mul_right (fuel + 1) tot
  unfold insChainI
  omega

end

end LNF.Irreducible
