module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.ChainCost
public import LNF.Irreducible.ClaimListCost

public section

/-! L04 (paper claims: `irred:prop:worst`, `irred:inline:record_size_definition`): the composed update
drivers costed with the records they actually examine, and bounded in `R_max` with no free `scan`.

`IncCostI`/`DecCostI` are `IncCost`/`DecCost` with every walk charged the records stored where it
examines (`propCostI`, `unpropCostI`, `delCost3I`, `insCostI`).  Each constructor carries the hypothesis
that defines `R_max` for that branch (`R_max` bounds the records stored at the examined vertices during
the operation): a bound on the branch's observation list (`propObs`, `unpropObs`, `delObs3`), or, for
the back/cross insertion, on the record count of every vertex of the pre- and post-state collapse (the
dispatch's own examinations are then derived, not assumed: `nontree_insert_costI`).

Every walk is also charged its header-chain steps (`chainSteps`, `unpropSteps`, `delChain3I`,
`insChainI`, `ChainCost`), one unit per stage it writes or rewrites (`X_chain`).  The back/cross
insertion is also charged the worklist runs that compute each affected stage's claim list (`ks`, one
unit per seed and pop, `RunC`; `ClaimListCost`), so the run charges all the work of the update.

* `inc_cost_leI`/`dec_cost_leI`: every instrumented run from an exact pre-state costs at most
  `driverBound … R_max` = `costBound … (R_max + 1) + n(1 + n + R_max) + (m + R)`, where
  `costBound … (R_max + 1)` = `1 + P·(R_max+1) + 6n(P+1) + (m+R)(3 + 2P + (W+1)·(R_max+1))` (the `+1`
  pays the walks' chain steps) and the last two terms pay the claim-list worklists; with `P = n` and
  the one-level walks of FIXES I16 (`W = 0`) this is `O(n² + (m+R)(n + R_max))`, inside the paper's
  `O(n² + m + (m+R_max)·n·R_max)`.
* `inc_correct_costedI`/`dec_correct_costedI`: an instrumented run exists (with `R_max` the maximum of
  the observed records), every instrumented run ends exact and obeys the bound. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

theorem exists_bound (l : List Nat) : ∃ R, ∀ r ∈ l, r ≤ R := by
  induction l with
  | nil => exact ⟨0, fun _ h => by cases h⟩
  | cons a l ih =>
    obtain ⟨R, hR⟩ := ih
    refine ⟨max a R, fun r hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (hR r h) (Nat.le_max_right _ _)

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- `treeInsCost` charging the records examined. -/
noncomputable abbrev treeInsCostI (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (M : Nat → Option Nat) (c F n : Nat) (lw : List Nat) (ms0 : MState) : Nat :=
  1 + c + delCost3I C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
      (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F ms0 +
    delChain3I C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
      (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F ms0 +
    regSweepCost C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M (fun _ => True) F lw

/-- `treeDelCost` charging the records examined. -/
noncomputable abbrev treeDelCostI (C C' : NConf Nat) (verts O Oc : List Nat) (y : Nat)
    (top : Option Nat) (M : Nat → Option Nat) (c F n fuel : Nat) (wl0 : List Nat)
    (ms0 : MState) : Nat :=
  1 + c + delCost3I C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0 +
    delChain3I C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0 +
    coneCost (sweepNb C' verts (delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0))
      (fun w => ¬ AncO C'.jungle (some w) top) fuel (wl0, []) +
    regSweepCost C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
      (delVisited C' verts top (delState C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0) fuel wl0)

/-- `ntDelCost` charging the records examined. -/
noncomputable abbrev ntDelCostI (C C' : NConf Nat) (verts O : List Nat) (x y : Nat)
    (M : Nat → Option Nat) (c F n nu H fuel : Nat) (wl0 : List Nat) (ms0 : MState) : Nat :=
  1 + unpropCostI verts (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0 +
    unpropSteps (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0 + c +
    delCost3I C C' verts O O (Aff C' x y) M (popList C C' verts O (Aff C' x y) M F) n F
      (ntPre C verts O x y nu ms0) +
    delChain3I C C' verts O O (Aff C' x y) M (popList C C' verts O (Aff C' x y) M F) n F
      (ntPre C verts O x y nu ms0) +
    coneCost (sweepNb C' verts (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F)
        n F nu ms0)) (fun w => C'.jungle.Anc H w ∧ w ≠ H) fuel (wl0, []) +
    regSweepCost C C' verts O O (Aff C' x y) M (fun _ => True) F
      (ntVisited C' verts H (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F)
        n F nu ms0) fuel wl0)

/-- The records the non-tree deletion examines: the record walk, then Phase 3. -/
noncomputable abbrev ntObs (C C' : NConf Nat) (verts O : List Nat) (x y : Nat)
    (M : Nat → Option Nat) (F n nu : Nat) (ms0 : MState) : List Nat :=
  unpropObs verts (KK C verts O).hdr y x nu ((KK C verts O).hdr y) ms0 ++
    delObs3 C C' verts O O (Aff C' x y) M (popList C C' verts O (Aff C' x y) M F) n F
      (ntPre C verts O x y nu ms0)

theorem ntDelCostI_le_scan (M : Nat → Option Nat) (c F n nu H fuel Rmax : Nat) (wl0 : List Nat)
    (ms0 : MState) (hb : ∀ r ∈ ntObs C C' verts O x y M F n nu ms0, r ≤ Rmax) :
    ntDelCostI C C' verts O x y M c F n nu H fuel wl0 ms0 ≤
      ntDelCost C C' verts O x y M c F n nu H (Rmax + 1) fuel wl0 ms0 := by
  have a := unprop_le_scan1 verts (KK C verts O).hdr y x Rmax nu ((KK C verts O).hdr y) ms0
    (fun r hr => hb r (List.mem_append_left _ hr))
  have b := delCost3_le_scan1 (C := C) (C' := C') (verts := verts) (O := O) (Oc := O) (Aff C' x y) M
    (popList C C' verts O (Aff C' x y) M F) n F Rmax (ntPre C verts O x y nu ms0)
    (fun r hr => hb r (List.mem_append_right _ hr))
  unfold ntDelCostI ntDelCost
  omega

theorem treeInsCostI_le_scan (M : Nat → Option Nat) (c F n Rmax : Nat) (lw : List Nat) (ms0 : MState)
    (y : Nat)
    (hb : ∀ r ∈ delObs3 C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
      (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F ms0, r ≤ Rmax) :
    treeInsCostI C C' verts O Oc y M c F n lw ms0 ≤
      treeInsCost C C' verts O Oc y M c F n (Rmax + 1) lw ms0 := by
  have b := delCost3_le_scan1 (C := C) (C' := C') (verts := verts) (O := O) (Oc := Oc)
    (CandSetIns (KK C verts Oc) C'.jungle y) M
    (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F Rmax ms0 hb
  unfold treeInsCostI treeInsCost
  omega

theorem treeDelCostI_le_scan {top : Option Nat} (M : Nat → Option Nat) (c F n fuel Rmax : Nat)
    (wl0 : List Nat) (ms0 : MState) (y : Nat)
    (hb : ∀ r ∈ delObs3 C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F ms0, r ≤ Rmax) :
    treeDelCostI C C' verts O Oc y top M c F n fuel wl0 ms0 ≤
      treeDelCost C C' verts O Oc y top M c F n (Rmax + 1) fuel wl0 ms0 := by
  have b := delCost3_le_scan1 (C := C) (C' := C') (verts := verts) (O := O) (Oc := Oc)
    (delCand C C' verts Oc y top) M
    (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F Rmax ms0 hb
  unfold treeDelCostI treeDelCost
  omega

/-! ### The instrumented driver runs -/

/-- The bound of every instrumented update: `costBound` with scan `R_max + 1`, plus the claim-list
worklists of a back/cross insertion (`n (1 + n + R_max) + (m + R)`, `claim_list_cost`). -/
@[expose] def driverBound (nV mE R P W Rmax : Nat) : Nat :=
  costBound nV mE R P W (Rmax + 1) + (nV * (1 + nV + Rmax) + (mE + R))

open Classical in
/-- A run of the insertion driver annotated with the records it actually examines.  `Rmax` bounds the
records stored at the examined vertices during the operation.  The back/cross branch also carries the
terminal worklist runs (`ks`, `cl`) that compute each affected stage's claim list, and pays their pops. -/
inductive IncCostI (C C' : NConf Nat) (verts O Oc : List Nat) (x y P W Rmax : Nat) (s : LState) :
    LState → Nat → Prop
  | self : x = y →
      IncCostI C C' verts O Oc x y P W Rmax s ⟨s.hdr, selfRetype s.ms x .nonheader .self⟩ 1
  | fwd (n : Nat) : C'.jungle = C.jungle → C.jungle.Anc x y → x ≠ y →
      prk C.jungle verts y ≤ n → n ≤ P →
      (∀ r ∈ propObs verts (Flow.ofConfiguration C verts).anc s.hdr y x n (s.hdr y) s.ms, r ≤ Rmax) →
      IncCostI C C' verts O Oc x y P W Rmax s
        ⟨s.hdr, (propagate (Flow.ofConfiguration C verts).anc s.hdr y x n (s.hdr y) s.ms).2⟩
        (1 + propCostI verts (Flow.ofConfiguration C verts).anc s.hdr y x n (s.hdr y) s.ms +
          chainSteps (Flow.ofConfiguration C verts).anc s.hdr y x n (s.hdr y) s.ms)
  | nontree (nu fuel n : Nat) (ks : Nat → Nat) (cl : Nat → List Nat) :
      C'.jungle = C.jungle → ¬ C.jungle.Anc x y →
      prk C.jungle verts y ≤ nu → (∀ w ∈ verts, prk C'.jungle verts w < n) →
      nu ≤ P → fuel ≤ W → n ≤ P →
      (∀ v ∈ verts, recCount (KK C verts Oc) verts v ≤ Rmax) →
      (∀ v ∈ verts, recCount (KK C' verts Oc) verts v ≤ Rmax) →
      (∀ g ∈ Oc, Aff C x y g → RunC (realEmit C C' verts Oc x y n g) (fun _ => 0)
        (realSeeds C C' verts Oc x y n g, []) ([], cl g) (ks g)) →
      IncCostI C C' verts O Oc x y P W Rmax s ⟨(dfoldReal C C' verts Oc x y n Oc).2,
        insRec C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel
          (envReal C C' verts Oc x y n) (realCl C C' verts Oc x y n) s.ms⟩
        (1 + insCostI C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel n s.ms +
          insChainI C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel n s.ms +
          ((Oc.filter fun g => decide (Aff C x y g)).map ks).sum)
  | tree {l : List Nat} {M : Nat → Option Nat} {c : Nat} (F n : Nat) (lw : List Nat) :
      InsUpdate C C' x y →
      DetachRunC (KK C verts Oc) C'.jungle (CandSetIns (KK C verts Oc) C'.jungle y) l M c →
      (∀ v, CandSetIns (KK C verts Oc) C'.jungle y v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n →
      (∀ v ∈ verts, C'.jungle.Anc y v → v ∈ lw) → lw.Nodup → (∀ v ∈ lw, v ∈ verts) →
      F ≤ P → n ≤ W + 1 →
      (∀ r ∈ delObs3 C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
        (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F s.ms, r ≤ Rmax) →
      IncCostI C C' verts O Oc x y P W Rmax s
        ⟨onVerts verts (regSweep C C' verts Oc O (CandSetIns (KK C verts Oc) C'.jungle y) M
          (fun _ => True) F lw),
         delState C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
          (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F s.ms⟩
        (treeInsCostI C C' verts O Oc y M c F n lw s.ms)

/-- A run of the deletion driver annotated with the records it actually examines. -/
inductive DecCostI (C C' : NConf Nat) (verts O Oc : List Nat) (x y : Nat) (top : Option Nat)
    (P W Rmax : Nat) (s : LState) : LState → Nat → Prop
  | self : x = y →
      DecCostI C C' verts O Oc x y top P W Rmax s ⟨s.hdr, selfRetype s.ms x .self .nonheader⟩ 1
  | fwd (n : Nat) : C.jungle.parent y ≠ some x → C.jungle.Anc x y → x ≠ y →
      prk C.jungle verts y ≤ n → n ≤ P →
      (∀ r ∈ unpropObs verts s.hdr y x n (s.hdr y) s.ms, r ≤ Rmax) →
      DecCostI C C' verts O Oc x y top P W Rmax s ⟨s.hdr, unpropagate s.hdr y x n (s.hdr y) s.ms⟩
        (1 + unpropCostI verts s.hdr y x n (s.hdr y) s.ms + unpropSteps s.hdr y x n (s.hdr y) s.ms)
  | nontree {l : List Nat} {M : Nat → Option Nat} {c : Nat} (F n nu H : Nat) (wl0 : List Nat)
      (fuel : Nat) :
      C.jungle.parent y ≠ some x → ¬ C.jungle.Anc x y →
      DetachRunC (KK C verts Oc) C'.jungle (Aff C' x y) l M c → (∀ v, Aff C' x y v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n → prk C.jungle verts y ≤ nu →
      (∀ c, Aff C' x y c → C'.jungle.Anc H c) → x ∈ wl0 → (∀ w ∈ wl0, w ∈ verts) →
      verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel →
      wl0.Nodup → F ≤ P → n ≤ W + 1 → nu ≤ P →
      (∀ r ∈ ntObs C C' verts Oc x y M F n nu s.ms, r ≤ Rmax) →
      DecCostI C C' verts O Oc x y top P W Rmax s
        ⟨onVerts verts (regSweep C C' verts Oc Oc (Aff C' x y) M (fun _ => True) F
          (ntVisited C' verts H
            (ntState C C' verts Oc x y M (popList C C' verts Oc (Aff C' x y) M F) n F nu s.ms)
            fuel wl0)),
         ntState C C' verts Oc x y M (popList C C' verts Oc (Aff C' x y) M F) n F nu s.ms⟩
        (ntDelCostI C C' verts Oc x y M c F n nu H fuel wl0 s.ms)
  | tree {l : List Nat} {M : Nat → Option Nat} {c : Nat} (F n : Nat) (wl0 : List Nat)
      (fuel : Nat) :
      C.jungle.parent y = some x →
      DetachRunC (KK C verts Oc) C'.jungle (delCand C C' verts Oc y top) l M c →
      (∀ v, delCand C C' verts Oc y top v → v ∈ l) →
      (∀ w ∈ verts, prk C'.jungle verts w < F) → 1 ≤ n →
      (∀ s, DelSeed C C' x y top s → s ∈ wl0) → (∀ w ∈ wl0, w ∈ verts) →
      verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel →
      wl0.Nodup → F ≤ P → n ≤ W + 1 →
      (∀ r ∈ delObs3 C C' verts O Oc (delCand C C' verts Oc y top) M
        (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms, r ≤ Rmax) →
      DecCostI C C' verts O Oc x y top P W Rmax s
        ⟨onVerts verts (regSweep C C' verts Oc O (delCand C C' verts Oc y top) M (fun _ => True) F
          (delVisited C' verts top
            (delState C C' verts O Oc (delCand C C' verts Oc y top) M
              (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms) fuel wl0)),
         delState C C' verts O Oc (delCand C C' verts Oc y top) M
          (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms⟩
        (treeDelCostI C C' verts O Oc y top M c F n fuel wl0 s.ms)

/-- An instrumented run is a run of the insertion driver. -/
theorem IncCostI.step {P W Rmax : Nat} {s s' : LState} {k : Nat}
    (r : IncCostI C C' verts O Oc x y P W Rmax s s' k) : IncStep C C' verts O Oc x y s s' := by
  cases r with
  | self e => exact IncStep.self e
  | fwd n hj a xy hn _ _ => exact IncStep.fwd n hj a xy hn
  | nontree nu fuel n _ _ hj na hnu hn _ _ _ _ _ _ => exact IncStep.nontree nu fuel n hj na hnu hn
  | tree F n lw U rc hl hF hn hlw _ _ _ _ _ => exact IncStep.tree F n lw U rc.run hl hF hn hlw

/-- An instrumented run is a run of the deletion driver. -/
theorem DecCostI.step {top : Option Nat} {P W Rmax : Nat} {s s' : LState} {k : Nat}
    (r : DecCostI C C' verts O Oc x y top P W Rmax s s' k) : DecStep C C' verts O Oc x y top s s' := by
  cases r with
  | self e => exact DecStep.self e
  | fwd n nt a xy hn _ _ => exact DecStep.fwd n nt a xy hn
  | nontree F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel _ _ _ _ _ =>
    exact DecStep.nontree F n nu H wl0 fuel nt na rc.run hl hF hn hnu hH hx hwl hfuel
  | tree F n wl0 fuel t rc hl hF hn hseed hwl hfuel _ _ _ _ =>
    exact DecStep.tree F n wl0 fuel t rc.run hl hF hn hseed hwl hfuel

/-- **Every instrumented insertion run from an exact pre-state costs at most the `R_max` bound.**
No free `scan`: the walks' charges are the records stored where they examine, bounded by `R_max`. -/
theorem inc_cost_leI (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W Rmax : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : IncCostI C C' verts O Oc x y P W Rmax s s' k) :
    k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W Rmax := by
  unfold driverBound
  cases r with
  | self e =>
    have := inc_cost_le D B nex xv yv vnd P W (Rmax + 1) hP s hs (IncCost.self e)
    omega
  | fwd n hj a xy hn nP hb =>
    have r' : IncCost C C' verts O Oc x y P W (Rmax + 1) s _ _ := IncCost.fwd n hj a xy hn nP
    have := inc_cost_le D B nex xv yv vnd P W (Rmax + 1) hP s hs r'
    have c := walk_le_scan1 verts (Flow.ofConfiguration C verts).anc s.hdr y x Rmax n
      (s.hdr y) s.ms hb
    omega
  | nontree nu fuel n ks cl hj na hnu hn nuP fP nP hRpre hRpost hrun =>
    unfold costBound
    have eo := D.order_eq hj
    subst eo
    have a := nontree_insert_costI D hj B.edge' nex xv yv na vnd s hs nu hnu fuel n hn Rmax hRpre hRpost
    have ch := nontree_insert_chainI D hj B.edge' nex xv yv na vnd s hs nu hnu fuel n hn
    have cls := claim_list_cost (insSet_of D hj B.edge' xv yv na) vnd n hn Rmax hRpost ks cl hrun
    have cls' : O.length * (1 + verts.length + Rmax) ≤ verts.length * (1 + verts.length + Rmax) :=
      Nat.mul_le_mul_right _ (order_length D vnd)
    generalize edgeCount C' verts + recSize (KK C' verts O) verts O = MR at a ch cls ⊢
    have b : nu * (Rmax + 1) ≤ P * (Rmax + 1) := Nat.mul_le_mul_right _ nuP
    have b' : nu * (Rmax + 1) = nu * Rmax + nu := Nat.mul_succ nu Rmax
    have c1 : (fuel + 1) * (Rmax + 1) ≤ (W + 1) * (Rmax + 1) := Nat.mul_le_mul_right _ (by omega)
    have c : MR * (n + (fuel + 1) * (Rmax + 1)) ≤ MR * (3 + 2 * P + (W + 1) * (Rmax + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have c' : MR * (n + (fuel + 1) * (Rmax + 1)) =
        MR * (n + (fuel + 1) * Rmax) + MR * (fuel + 1) := by
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.mul_add]
    have ol := order_length D vnd
    have d : verts.length ≤ verts.length * (P + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  | @tree l M c F n lw U rc hl hF hn hlw lwnd lwv FP nP hb =>
    have r' : IncCost C C' verts O Oc x y P W (Rmax + 1) s _ _ :=
      IncCost.tree F n lw U rc hl hF hn hlw lwnd lwv FP nP
    have := inc_cost_le D B nex xv yv vnd P W (Rmax + 1) hP s hs r'
    have c := treeInsCostI_le_scan (C := C) (C' := C') (verts := verts) (O := O) (Oc := Oc) _ c F n Rmax
      lw s.ms y hb
    omega

/-- **Every instrumented deletion run from an exact pre-state costs at most the `R_max` bound.** -/
theorem dec_cost_leI {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W Rmax : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : DecCostI C C' verts O Oc x y top P W Rmax s s' k) :
    k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W Rmax := by
  unfold driverBound
  refine Nat.le_trans ?_ (Nat.le_add_right _ _)
  cases r with
  | self e => exact dec_cost_le D B ex xv yv vnd P W (Rmax + 1) hP s hs (DecCost.self e)
  | fwd n nt a xy hn nP hb =>
    have r' : DecCost C C' verts O Oc x y top P W (Rmax + 1) s _ _ := DecCost.fwd n nt a xy hn nP
    have := dec_cost_le D B ex xv yv vnd P W (Rmax + 1) hP s hs r'
    have c := unprop_le_scan1 verts s.hdr y x Rmax n (s.hdr y) s.ms hb
    omega
  | @nontree l M c F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel wnd FP nP nuP hb =>
    have r' : DecCost C C' verts O Oc x y top P W (Rmax + 1) s _ _ :=
      DecCost.nontree F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel wnd FP nP nuP
    have := dec_cost_le D B ex xv yv vnd P W (Rmax + 1) hP s hs r'
    have c := ntDelCostI_le_scan (C := C) (C' := C') (verts := verts) (O := Oc) (x := x) (y := y)
      _ c F n nu H fuel Rmax wl0 s.ms hb
    omega
  | @tree l M c F n wl0 fuel t rc hl hF hn hseed hwl hfuel wnd FP nP hb =>
    have r' : DecCost C C' verts O Oc x y top P W (Rmax + 1) s _ _ :=
      DecCost.tree F n wl0 fuel t rc hl hF hn hseed hwl hfuel wnd FP nP
    have := dec_cost_le D B ex xv yv vnd P W (Rmax + 1) hP s hs r'
    have c := treeDelCostI_le_scan (C := C) (C' := C') (verts := verts) (O := O) (Oc := Oc) (top := top)
      _ c F n fuel Rmax wl0 s.ms y hb
    omega

/-- **Instrumented insertion runs exist** (with `R_max` the largest examined record count), and every
one ends exact and costs at most the `R_max` bound. -/
theorem inc_correct_costedI (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (nex : ¬ C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (s : LState) (hs : Exact C verts Oc s) :
    (∃ Rmax s' k, IncCostI C C' verts O Oc x y P W Rmax s s' k) ∧
    ∀ Rmax s' k, IncCostI C C' verts O Oc x y P W Rmax s s' k → Exact C' verts O s' ∧
      k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W Rmax := by
  refine ⟨?_, fun Rmax _ _ r => ⟨inc_exact D B nex xv yv s hs r.step,
    inc_cost_leI D B nex xv yv vnd P W Rmax hP s hs r⟩⟩
  obtain ⟨s', k, r⟩ := inc_cost_total D B yv P W 0 hP hP' vnd s
  cases r with
  | self e => exact ⟨0, _, _, IncCostI.self e⟩
  | fwd n hj a xy hn nP =>
    obtain ⟨R, hR⟩ := exists_bound (propObs verts (Flow.ofConfiguration C verts).anc s.hdr y x n
      (s.hdr y) s.ms)
    exact ⟨R, _, _, IncCostI.fwd n hj a xy hn nP hR⟩
  | nontree nu fuel n hj na hnu hn nuP fP nP =>
    obtain ⟨R, hR⟩ := exists_bound (verts.map (recCount (KK C verts Oc) verts) ++
      verts.map (recCount (KK C' verts Oc) verts))
    have eo := D.order_eq hj
    subst eo
    obtain ⟨ks, cl, hrun⟩ := claim_list_runs (insSet_of D hj B.edge' xv yv na) n hn
    exact ⟨R, _, _, IncCostI.nontree nu fuel n ks cl hj na hnu hn nuP fP nP
      (fun v hv => hR _ (List.mem_append_left _ (List.mem_map_of_mem hv)))
      (fun v hv => hR _ (List.mem_append_right _ (List.mem_map_of_mem hv))) hrun⟩
  | @tree l M c F n lw U rc hl hF hn hlw lwnd lwv FP nP =>
    obtain ⟨R, hR⟩ := exists_bound (delObs3 C C' verts O Oc (CandSetIns (KK C verts Oc) C'.jungle y) M
      (popList C C' verts Oc (CandSetIns (KK C verts Oc) C'.jungle y) M F) n F s.ms)
    exact ⟨R, _, _, IncCostI.tree F n lw U rc hl hF hn hlw lwnd lwv FP nP hR⟩

/-- **Instrumented deletion runs exist, end exact, and cost at most the `R_max` bound.** -/
theorem dec_correct_costedI {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (vnd : verts.Nodup)
    (P W : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s) :
    (∃ Rmax s' k, DecCostI C C' verts O Oc x y top P W Rmax s s' k) ∧
    ∀ Rmax s' k, DecCostI C C' verts O Oc x y top P W Rmax s s' k → Exact C' verts O s' ∧
      k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W Rmax := by
  refine ⟨?_, fun Rmax _ _ r => ⟨dec_exact D B ex xv yv s hs r.step,
    dec_cost_leI D B ex xv yv vnd P W Rmax hP s hs r⟩⟩
  obtain ⟨s', k, r⟩ := dec_cost_total D B ex xv yv childIn P W 0 hP hP' vnd s
  cases r with
  | self e => exact ⟨0, _, _, DecCostI.self e⟩
  | fwd n nt a xy hn nP =>
    obtain ⟨R, hR⟩ := exists_bound (unpropObs verts s.hdr y x n (s.hdr y) s.ms)
    exact ⟨R, _, _, DecCostI.fwd n nt a xy hn nP hR⟩
  | @nontree l M c F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel wnd FP nP nuP =>
    obtain ⟨R, hR⟩ := exists_bound (ntObs C C' verts Oc x y M F n nu s.ms)
    exact ⟨R, _, _, DecCostI.nontree F n nu H wl0 fuel nt na rc hl hF hn hnu hH hx hwl hfuel wnd
      FP nP nuP hR⟩
  | @tree l M c F n wl0 fuel t rc hl hF hn hseed hwl hfuel wnd FP nP =>
    obtain ⟨R, hR⟩ := exists_bound (delObs3 C C' verts O Oc (delCand C C' verts Oc y top) M
      (popList C C' verts Oc (delCand C C' verts Oc y top) M F) n F s.ms)
    exact ⟨R, _, _, DecCostI.tree F n wl0 fuel t rc hl hF hn hseed hwl hfuel wnd FP nP hR⟩

end

end LNF.Irreducible
