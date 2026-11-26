module

public import LNF.Irreducible.ScanFreeDriver
import LNF.Irreducible.CostParts
import LNF.Irreducible.ChainCost

public section

/-! L05 (paper claim: `irred:inline:per_term_cost`): the cost of every driver branch, split into the
paper's five terms.

The terms, in the unit-cost model of `ScanFreeDriver` (every charge of the model is assigned to exactly
one field, so the split is an identity, not an inequality):

* `X_rec`   records examined: the `cntAt` charges of the propagation walks (`popCostI`,
  `propCostI`, `pairsCostI`) and of the record walk of a deletion (`unpropCostI`);
* `X_chain` header-chain climbs: the lifts' climbs (`lift · group size`, `lift · scanned pairs`), the
  Phase-2 detach climbs `c` (`DetachRunC`), the Phase-4 lift sweep (`regSweepCost`), and one unit per
  stage the propagation and record walks climb (`chainSteps`, `unpropSteps`, `delChain3I`,
  `insChainI`; `ChainCost`);
* `X_path`  materialized tree-path length of the candidate collection: zero here, the candidate sets
  are predicates of the model (Phase 1 is not charged; `phase1List_length_le` gives one test per scanned
  vertex but the tree-path walks are unmodelled);
* `X_pred`  predecessor inspections: the scanned pairs of a Phase-3 pop (`|groupPairs|`) and the cone
  sweep's neighbour inspections (`coneCost`);
* `X_scan`  one unit per stage of the order, per pop, and per driver step.

Per branch: `fwdIncParts`, `nontreeIncParts`, `treeIncParts`, `fwdDecParts`, `ntDecParts`,
`treeDecParts`, each with `*_total : cost = parts.total`.  `IncCostI.total_eq_parts` and
`DecCostI.total_eq_parts` state it for a run (the back/cross insertion adds `ntChainParts` and the
claim-list worklist pops `claimParts`).  Charged outside the driver model (and added to the paper
bounds and the split separately, `PerTermParts`): the Phase-1 collection (`phase1Run`); the DFS
backend's repair is excluded by the paper's statement. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

@[expose] def CostParts.zero : CostParts := ⟨0, 0, 0, 0, 0⟩

theorem CostParts.zero_total : CostParts.zero.total = 0 := rfl

theorem CostParts.add_zero_total (a : CostParts) : (a.add CostParts.zero).total = a.total := by
  rw [CostParts.total_add]; rfl

/-! ### The dispatch -/

section
variable (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (fuel lift : Nat)
  (env : Nat → Nat → MState → CollEnv)

/-- The dispatch claims of stage `g`, split: `X_rec` the pops' record charges, `X_chain` the lifts. -/
@[expose] noncomputable def claimsParts (g : Nat) : List Nat → MState → CostParts
  | [], _ => CostParts.zero
  | v :: L, ms =>
    (⟨popCostI verts anc K.hdr g fuel (callsOf (env g v ms) g v) ms,
      lift * grpSize (env g v ms) v, 0, 0, 0⟩ : CostParts).add
      (claimsParts g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms))

theorem claimsParts_total (g : Nat) : ∀ (L : List Nat) (ms : MState),
    (claimsParts verts anc K fuel lift env g L ms).total = claimsCostI verts anc K fuel lift env g L ms
  | [], _ => rfl
  | v :: L, ms => by
    simp only [claimsParts, claimsCostI, CostParts.total_add,
      claimsParts_total g L (runCalls anc K g fuel (callsOf (env g v ms) g v) ms)]
    simp only [CostParts.total] <;> omega

open Classical in
/-- The dispatch, split: one `X_scan` unit per stage, plus the claims' split at an affected stage. -/
@[expose] noncomputable def dispParts (A : Nat → Prop) (cl : Nat → List Nat) : List Nat → MState → CostParts
  | [], _ => CostParts.zero
  | g :: L, ms =>
    if A g then
      (⟨0, 0, 0, 0, 1⟩ : CostParts).add
        ((claimsParts verts anc K fuel lift env g (cl g) (markHdr ms g)).add
          (dispParts A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g))))
    else (⟨0, 0, 0, 0, 1⟩ : CostParts).add (dispParts A cl L ms)

open Classical in
theorem dispParts_total (A : Nat → Prop) (cl : Nat → List Nat) : ∀ (L : List Nat) (ms : MState),
    (dispParts verts anc K fuel lift env A cl L ms).total = dispCostI verts anc K fuel lift env A cl L ms
  | [], _ => rfl
  | g :: L, ms => by
    by_cases a : A g
    · simp only [dispParts, dispCostI, if_pos a, CostParts.total_add,
        claimsParts_total, dispParts_total A cl L]
      simp only [CostParts.total] <;> omega
    · simp only [dispParts, dispCostI, if_neg a, CostParts.total_add, dispParts_total A cl L]
      simp only [CostParts.total] <;> omega

end

/-! ### Phase 3 -/

section
variable (C' : NConf Nat) (verts : List Nat)

/-- A Phase-3 pop, split: `X_scan` the pop's unit, `X_pred` its scanned pairs, `X_chain` their
lifts, `X_rec` the pairs' walks. -/
@[expose] noncomputable def popRecParts (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift v : Nat)
    (ms : MState) : CostParts :=
  ⟨pairsCostI C' verts hdr lf n h (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms),
    (groupPairs C' verts v (closeAt C' v ms)).length * lift, 0,
    (groupPairs C' verts v (closeAt C' v ms)).length, 1⟩

theorem popRecParts_total (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift v : Nat)
    (ms : MState) :
    (popRecParts C' verts hdr lf n h lift v ms).total = popRecCostI C' verts hdr lf n h lift v ms := by
  unfold popRecParts popRecCostI
  simp only [CostParts.total, Nat.mul_add, Nat.mul_one]
  omega

@[expose] noncomputable def stageParts (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift : Nat) :
    List Nat → MState → CostParts
  | [], _ => CostParts.zero
  | v :: L, ms => (popRecParts C' verts hdr lf n h lift v ms).add
      (stageParts hdr lf n h lift L (popRec C' verts hdr lf n h v ms))

theorem stageParts_total (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift : Nat) :
    ∀ (L : List Nat) (ms : MState),
      (stageParts C' verts hdr lf n h lift L ms).total = stageCostI C' verts hdr lf n h lift L ms
  | [], _ => rfl
  | v :: L, ms => by
    simp only [stageParts, stageCostI, CostParts.total_add, popRecParts_total,
      stageParts_total hdr lf n h lift L]

open Classical in
@[expose] noncomputable def p3Parts (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n lift : Nat) :
    List Nat → List Nat → MState → CostParts
  | _, [], _ => CostParts.zero
  | done, h :: r, ms =>
    (⟨0, 0, 0, 0, 1⟩ : CostParts).add
      ((if All h then stageParts C' verts (hdrOf done) (lfOf done h) n h lift (clOf done h) ms
        else CostParts.zero).add
        (p3Parts All hdrOf lfOf clOf n lift (done ++ [h]) r
          (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)))

open Classical in
theorem p3Parts_total (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n lift : Nat) :
    ∀ (done r : List Nat) (ms : MState),
      (p3Parts C' verts All hdrOf lfOf clOf n lift done r ms).total =
        p3CostI C' verts All hdrOf lfOf clOf n lift done r ms
  | _, [], _ => rfl
  | done, h :: r, ms => by
    have ih := p3Parts_total All hdrOf lfOf clOf n lift (done ++ [h]) r
      (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)
    by_cases a : All h
    · simp only [p3Parts, p3CostI, if_pos a, CostParts.total_add] at ih ⊢
      rw [ih, stageParts_total]
      simp only [CostParts.total] <;> omega
    · simp only [p3Parts, p3CostI, if_neg a, CostParts.total_add] at ih ⊢
      rw [ih, CostParts.zero_total]
      simp only [CostParts.total] <;> omega

end

/-! ### The driver branches -/

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- Forward insertion: the record walk (`X_rec`), its header-chain steps (`X_chain`), one step. -/
@[expose] noncomputable def fwdIncParts (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (x y n : Nat) (ms : MState) : CostParts :=
  ⟨propCostI verts anc hdr y x n (hdr y) ms, chainSteps anc hdr y x n (hdr y) ms, 0, 0, 1⟩

theorem fwdIncParts_total (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (x y n : Nat) (ms : MState) :
    (fwdIncParts verts anc hdr x y n ms).total =
      1 + propCostI verts anc hdr y x n (hdr y) ms + chainSteps anc hdr y x n (hdr y) ms := by
  unfold fwdIncParts; simp only [CostParts.total] <;> omega

open Classical in
/-- The claim-list worklist pops of a back/cross insertion (one unit per seed and pop), as an `X_scan`
part. -/
@[expose] noncomputable def claimParts (C : NConf Nat) (O : List Nat) (x y : Nat) (ks : Nat → Nat) : CostParts :=
  ⟨0, 0, 0, 0, ((O.filter fun g => decide (Aff C x y g)).map ks).sum⟩

/-- The header-chain steps of a back/cross insertion's walks, as an `X_chain` part. -/
@[expose] noncomputable def ntChainParts (C C' : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y nu fuel n : Nat) (ms0 : MState) : CostParts :=
  ⟨0, insChainI C C' verts O anc x y nu fuel n ms0, 0, 0, 0⟩

/-- Back/cross insertion: the pre-pass walk, the dispatch, one driver step. -/
@[expose] noncomputable def nontreeIncParts (C C' : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y nu fuel n : Nat) (ms0 : MState) : CostParts :=
  (⟨propCostI verts anc (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0, 0, 0, 0, 1⟩ : CostParts).add
    (dispParts verts anc (KK C' verts O) fuel n (envReal C C' verts O x y n) (Aff C x y)
      (realCl C C' verts O x y n) O (insPre C verts O anc x y nu ms0))

theorem nontreeIncParts_total (C C' : NConf Nat) (verts O : List Nat) (anc : Nat → Nat → Bool)
    (x y nu fuel n : Nat) (ms0 : MState) :
    (nontreeIncParts C C' verts O anc x y nu fuel n ms0).total =
      1 + insCostI C C' verts O anc x y nu fuel n ms0 := by
  unfold nontreeIncParts insCostI
  rw [CostParts.total_add, dispParts_total]
  simp only [CostParts.total] <;> omega

/-- Adopting tree insertion: Phase 2 climbs, Phase 3, the lift sweep, one step. -/
@[expose] noncomputable def treeIncParts (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (M : Nat → Option Nat) (c F n : Nat) (lw : List Nat) (ms0 : MState) : CostParts :=
  (⟨0, c + regSweepCost C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M (fun _ => True) F lw +
      delChain3I C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
        (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F ms0,
    0, 0, 1⟩ : CostParts).add
    (p3Parts C' verts (CandSetIns (KK C verts Oc) C'.jungle y)
      (fun done => mixMap C C' verts Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M)
      (fun done h => p3Lift C C' verts Oc done (CandSetIns (KK C verts Oc) C'.jungle y) M h F F)
      (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F [] O
      (p2Drop (CandSetIns (KK C verts Oc) C'.jungle y)
        (p2Typ (Flow.ofConfiguration C' verts) (CandSetIns (KK C verts Oc) C'.jungle y) ms0)))

theorem treeIncParts_total (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (M : Nat → Option Nat) (c F n : Nat) (lw : List Nat) (ms0 : MState) :
    (treeIncParts C C' verts O Oc y M c F n lw ms0).total = treeInsCostI C C' verts O Oc y M c F n lw ms0 := by
  unfold treeIncParts treeInsCostI delCost3I delChain3I
  rw [CostParts.total_add, p3Parts_total]
  simp only [CostParts.total] <;> omega

/-- Forward deletion: the record walk plus one step. -/
@[expose] noncomputable def fwdDecParts (verts : List Nat) (hdr : Nat → Option Nat) (x y n : Nat)
    (ms : MState) : CostParts :=
  ⟨unpropCostI verts hdr y x n (hdr y) ms, unpropSteps hdr y x n (hdr y) ms, 0, 0, 1⟩

theorem fwdDecParts_total (verts : List Nat) (hdr : Nat → Option Nat) (x y n : Nat) (ms : MState) :
    (fwdDecParts verts hdr x y n ms).total =
      1 + unpropCostI verts hdr y x n (hdr y) ms + unpropSteps hdr y x n (hdr y) ms := by
  unfold fwdDecParts; simp only [CostParts.total] <;> omega

/-- Back/cross deletion: the record walk, Phase 2 climbs, Phase 3, the cone sweep (`X_pred`), the lift
sweep. -/
@[expose] noncomputable def ntDecParts (C C' : NConf Nat) (verts O : List Nat) (x y : Nat)
    (M : Nat → Option Nat) (c F n nu H fuel : Nat) (wl0 : List Nat) (ms0 : MState) : CostParts :=
  (⟨unpropCostI verts (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0,
    c + regSweepCost C C' verts O O (Aff C' x y) M (fun _ => True) F
      (ntVisited C' verts H (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F)
        n F nu ms0) fuel wl0) +
      unpropSteps (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0 +
      delChain3I C C' verts O O (Aff C' x y) M (popList C C' verts O (Aff C' x y) M F) n F
        (ntPre C verts O x y nu ms0),
    0,
    coneCost (sweepNb C' verts (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F)
        n F nu ms0)) (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel (wl0, []), 1⟩ : CostParts).add
    (p3Parts C' verts (Aff C' x y) (fun done => mixMap C C' verts O done (Aff C' x y) M)
      (fun done h => p3Lift C C' verts O done (Aff C' x y) M h F F)
      (popList C C' verts O (Aff C' x y) M F) n F [] O
      (p2Drop (Aff C' x y) (p2Typ (Flow.ofConfiguration C' verts) (Aff C' x y)
        (ntPre C verts O x y nu ms0))))

theorem ntDecParts_total (C C' : NConf Nat) (verts O : List Nat) (x y : Nat)
    (M : Nat → Option Nat) (c F n nu H fuel : Nat) (wl0 : List Nat) (ms0 : MState) :
    (ntDecParts C C' verts O x y M c F n nu H fuel wl0 ms0).total =
      ntDelCostI C C' verts O x y M c F n nu H fuel wl0 ms0 := by
  unfold ntDecParts ntDelCostI delCost3I delChain3I
  rw [CostParts.total_add, p3Parts_total]
  simp only [CostParts.total] <;> omega

/-- Tree deletion: Phase 2 climbs, Phase 3, the cone sweep, the lift sweep. -/
@[expose] noncomputable def treeDecParts (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (top : Option Nat) (M : Nat → Option Nat) (c F n fuel : Nat) (wl0 : List Nat)
    (ms0 : MState) : CostParts :=
  (⟨0, c + regSweepCost C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
      (delVisited C' verts top (delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0) fuel wl0) +
      delChain3I C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0, 0,
    coneCost (sweepNb C' verts (delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, []), 1⟩ : CostParts).add
    (p3Parts C' verts (delCand C C' verts Oc y top)
      (fun done => mixMap C C' verts Oc done (delCand C C' verts Oc y top) M)
      (fun done h => p3Lift C C' verts Oc done (delCand C C' verts Oc y top) M h F F)
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F [] O
      (p2Drop (delCand C C' verts Oc y top)
        (p2Typ (Flow.ofConfiguration C' verts) (delCand C C' verts Oc y top) ms0)))

theorem treeDecParts_total (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (top : Option Nat) (M : Nat → Option Nat) (c F n fuel : Nat) (wl0 : List Nat) (ms0 : MState) :
    (treeDecParts C C' verts O Oc y top M c F n fuel wl0 ms0).total =
      treeDelCostI C C' verts O Oc y top M c F n fuel wl0 ms0 := by
  unfold treeDecParts treeDelCostI delCost3I delChain3I
  rw [CostParts.total_add, p3Parts_total]
  simp only [CostParts.total] <;> omega

/-- **The insertion run's cost is the sum of its five terms.**  Every instrumented insertion run's cost
equals the total of the `CostParts` of its branch. -/
theorem IncCostI.total_eq_parts {P W Rmax : Nat} {s s' : LState} {k : Nat}
    (r : IncCostI C C' verts O Oc x y P W Rmax s s' k) :
    (x = y ∧ k = 1) ∨
    (∃ n, k = (fwdIncParts verts (Flow.ofConfiguration C verts).anc s.hdr x y n s.ms).total) ∨
    (∃ nu fuel n ks, k = (((nontreeIncParts C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel n
      s.ms).add (ntChainParts C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel n
      s.ms)).add (claimParts C Oc x y ks)).total) ∨
    (∃ (M : Nat → Option Nat) (c F n : Nat) (lw : List Nat),
      k = (treeIncParts C C' verts O Oc y M c F n lw s.ms).total) := by
  cases r with
  | self e => exact Or.inl ⟨e, rfl⟩
  | fwd n _ _ _ _ _ _ => exact Or.inr (Or.inl ⟨n, (fwdIncParts_total ..).symm⟩)
  | nontree nu fuel n ks _ _ _ _ _ _ _ _ _ _ _ =>
    refine Or.inr (Or.inr (Or.inl ⟨nu, fuel, n, ks, ?_⟩))
    rw [CostParts.total_add, CostParts.total_add, nontreeIncParts_total]
    simp only [ntChainParts, claimParts, CostParts.total]
    omega
  | @tree l M c F n lw _ _ _ _ _ _ _ _ _ _ _ =>
    exact Or.inr (Or.inr (Or.inr ⟨M, c, F, n, lw, (treeIncParts_total ..).symm⟩))

/-- **The deletion run's cost is the sum of its five terms.** -/
theorem DecCostI.total_eq_parts {top : Option Nat} {P W Rmax : Nat} {s s' : LState} {k : Nat}
    (r : DecCostI C C' verts O Oc x y top P W Rmax s s' k) :
    (x = y ∧ k = 1) ∨
    (∃ n, k = (fwdDecParts verts s.hdr x y n s.ms).total) ∨
    (∃ (M : Nat → Option Nat) (c F n nu H fuel : Nat) (wl0 : List Nat),
      k = (ntDecParts C C' verts Oc x y M c F n nu H fuel wl0 s.ms).total) ∨
    (∃ (M : Nat → Option Nat) (c F n fuel : Nat) (wl0 : List Nat),
      k = (treeDecParts C C' verts O Oc y top M c F n fuel wl0 s.ms).total) := by
  cases r with
  | self e => exact Or.inl ⟨e, rfl⟩
  | fwd n _ _ _ _ _ _ => exact Or.inr (Or.inl ⟨n, (fwdDecParts_total ..).symm⟩)
  | @nontree l M c F n nu H wl0 fuel _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact Or.inr (Or.inr (Or.inl ⟨M, c, F, n, nu, H, fuel, wl0,
      (ntDecParts_total ..).symm⟩))
  | @tree l M c F n wl0 fuel _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact Or.inr (Or.inr (Or.inr ⟨M, c, F, n, fuel, wl0,
      (treeDecParts_total ..).symm⟩))

end

end LNF.Irreducible
