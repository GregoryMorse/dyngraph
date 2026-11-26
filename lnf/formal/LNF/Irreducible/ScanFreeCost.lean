module

public import LNF.Irreducible.DispatchCostI
public import LNF.Irreducible.DriverCost

public section

/-! L04 (paper claims: `irred:prop:worst`, `irred:inline:record_size_definition`): the Phase-3 and
deletion walks charged the records they actually examine.

Computational model.  A walk examines, at every stage where it writes, the records stored at its
entry vertex `v` in the current state (`cntAt`), one unit per record.  The paper's `R_max` "bounds the
stored record incidences during the operation": here `R_max` bounds the records stored at the
examined vertex at the instants the run examines it.  Each walk therefore comes with an *observation
list* (`propObs`, `unpropObs`, and the nested lists of a pair scan, a pop, a stage and Phase 3): the
`cntAt` values the run charges, in order.  `R_max` is a bound for that list; any finite run has one
(its maximum, `exists_Rmax`).

For every layer the instrumented cost is at most the same layer's `scan`-form cost with `scan := R_max`
(`*_le_scan`): this closes the gap that the existing cost theorems carried a free `scan`, by tying it to
the records read. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Walks -/

open Classical in
/-- The records examined, stage by stage, by `propagate`: the `cntAt` at each writing stage. -/
@[expose] noncomputable def propObs (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w : Nat) : Nat → Option Nat → MState → List Nat
  | 0, _, _ => []
  | _ + 1, none, _ => []
  | n + 1, some h, ms =>
    if anc h w = true then []
    else if ms.ent h v w then []
    else cntAt verts ms v ::
      propObs verts anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w)

theorem propCostI_le_propCost (verts : List Nat) (anc : Nat → Nat → Bool) (hdr : Nat → Option Nat)
    (v w Rmax : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState),
      (∀ r ∈ propObs verts anc hdr v w n hh ms, r ≤ Rmax) →
      propCostI verts anc hdr v w n hh ms ≤ propCost anc hdr v w Rmax n hh ms := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [propCostI, propCost]
  | succ n ih =>
    intro hh ms hb
    cases hh with
    | none => simp [propCostI, propCost]
    | some h =>
      by_cases a : anc h w = true
      · simp [propCostI, propCost, a]
      · by_cases pr : ms.ent h v w
        · simp [propCostI, propCost, a, pr]
        · have hb' : cntAt verts ms v ≤ Rmax ∧
              ∀ r ∈ propObs verts anc hdr v w n (hdr h) (addRecs anc ms (markIrr ms h) h v w),
                r ≤ Rmax := by
            refine ⟨hb _ ?_, fun r hr => hb r ?_⟩
            · simp [propObs, a, pr]
            · simp [propObs, a, pr, hr]
          have := ih (hdr h) (addRecs anc ms (markIrr ms h) h v w) hb'.2
          simp only [propCostI, propCost, a, pr, if_false, Bool.false_eq_true]
          omega

open Classical in
/-- The records examined by `unpropagate`: the `cntAt` at each level it rewrites. -/
@[expose] noncomputable def unpropObs (verts : List Nat) (hdr : Nat → Option Nat) (v w : Nat) :
    Nat → Option Nat → MState → List Nat
  | 0, _, _ => []
  | _ + 1, none, _ => []
  | n + 1, some h, ms =>
    if ∃ e f, ms.ent h e f then
      cntAt verts ms h :: unpropObs verts hdr v w n (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
    else []

open Classical in
/-- `unpropagate`, charging the records stored at each rewritten level. -/
@[expose] noncomputable def unpropCostI (verts : List Nat) (hdr : Nat → Option Nat) (v w : Nat) :
    Nat → Option Nat → MState → Nat
  | 0, _, _ => 0
  | _ + 1, none, _ => 0
  | n + 1, some h, ms =>
    if ∃ e f, ms.ent h e f then
      cntAt verts ms h + unpropCostI verts hdr v w n (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
    else 0

theorem unpropCostI_le_unpropCost (verts : List Nat) (hdr : Nat → Option Nat) (v w Rmax : Nat) :
    ∀ (n : Nat) (hh : Option Nat) (ms : MState),
      (∀ r ∈ unpropObs verts hdr v w n hh ms, r ≤ Rmax) →
      unpropCostI verts hdr v w n hh ms ≤ unpropCost hdr v w Rmax n hh ms := by
  intro n
  induction n with
  | zero => intro hh ms _; simp [unpropCostI, unpropCost]
  | succ n ih =>
    intro hh ms hb
    cases hh with
    | none => simp [unpropCostI, unpropCost]
    | some h =>
      by_cases c : ∃ e f, ms.ent h e f
      · have h1 : cntAt verts ms h ≤ Rmax := hb _ (by simp [unpropObs, c])
        have := ih (hdr h) (demoteIfEmpty (dropRec ms h v w) h)
          (fun r hr => hb r (by simp [unpropObs, c, hr]))
        simp only [unpropCostI, unpropCost, if_pos c]
        omega
      · simp [unpropCostI, unpropCost, c]

/-! ### Phase 3 -/

section
variable (C' : NConf Nat) (verts : List Nat)

open Classical in
/-- `pairCost`, charging the records stored at the pair's entry. -/
@[expose] noncomputable def pairCostI (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) (ms : MState)
    (p : Nat × Nat) : Nat :=
  if C'.jungle.Anc h (lf p.1) then 0 else propCostI verts (ancB C') hdr p.2 p.1 n (some h) ms

open Classical in
@[expose] noncomputable def pairObs (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) (ms : MState)
    (p : Nat × Nat) : List Nat :=
  if C'.jungle.Anc h (lf p.1) then [] else propObs verts (ancB C') hdr p.2 p.1 n (some h) ms

@[expose] noncomputable def pairsCostI (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) :
    List (Nat × Nat) → MState → Nat
  | [], _ => 0
  | p :: L, ms => pairCostI C' verts hdr lf n h ms p +
      pairsCostI hdr lf n h L (pairStep C' hdr lf n h ms p)

@[expose] noncomputable def pairsObs (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) :
    List (Nat × Nat) → MState → List Nat
  | [], _ => []
  | p :: L, ms => pairObs C' verts hdr lf n h ms p ++
      pairsObs hdr lf n h L (pairStep C' hdr lf n h ms p)

theorem pairsCostI_le_scan (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h Rmax : Nat) :
    ∀ (L : List (Nat × Nat)) (ms : MState),
      (∀ r ∈ pairsObs C' verts hdr lf n h L ms, r ≤ Rmax) →
      pairsCostI C' verts hdr lf n h L ms ≤ pairsCost C' hdr lf n h Rmax L ms
  | [], _, _ => by simp [pairsCostI, pairsCost]
  | p :: L, ms, hb => by
    classical
    have ih := pairsCostI_le_scan hdr lf n h Rmax L (pairStep C' hdr lf n h ms p)
      (fun r hr => hb r (by simp [pairsObs, hr]))
    have hp : pairCostI C' verts hdr lf n h ms p ≤ pairCost C' hdr lf n h Rmax ms p := by
      unfold pairCostI pairCost
      by_cases a : C'.jungle.Anc h (lf p.1)
      · simp [a]
      · simp only [if_neg a]
        exact propCostI_le_propCost verts _ hdr p.2 p.1 Rmax n _ ms
          (fun r hr => hb r (by simp [pairsObs, pairObs, a, hr]))
    simp only [pairsCostI, pairsCost]
    omega

/-- One pop's cost, charging examined records. -/
@[expose] noncomputable def popRecCostI (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift v : Nat)
    (ms : MState) : Nat :=
  1 + (groupPairs C' verts v (closeAt C' v ms)).length * (1 + lift) +
    pairsCostI C' verts hdr lf n h (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms)

@[expose] noncomputable def popRecObs (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h v : Nat)
    (ms : MState) : List Nat :=
  pairsObs C' verts hdr lf n h (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms)

@[expose] noncomputable def stageCostI (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift : Nat) :
    List Nat → MState → Nat
  | [], _ => 0
  | v :: L, ms => popRecCostI C' verts hdr lf n h lift v ms +
      stageCostI hdr lf n h lift L (popRec C' verts hdr lf n h v ms)

@[expose] noncomputable def stageObs (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h : Nat) :
    List Nat → MState → List Nat
  | [], _ => []
  | v :: L, ms => popRecObs C' verts hdr lf n h v ms ++
      stageObs hdr lf n h L (popRec C' verts hdr lf n h v ms)

theorem stageCostI_le_scan (hdr : Nat → Option Nat) (lf : Nat → Nat) (n h lift Rmax : Nat) :
    ∀ (L : List Nat) (ms : MState),
      (∀ r ∈ stageObs C' verts hdr lf n h L ms, r ≤ Rmax) →
      stageCostI C' verts hdr lf n h lift L ms ≤ stageCost C' verts hdr lf n h Rmax lift L ms
  | [], _, _ => by simp [stageCostI, stageCost]
  | v :: L, ms, hb => by
    have ih := stageCostI_le_scan hdr lf n h lift Rmax L (popRec C' verts hdr lf n h v ms)
      (fun r hr => hb r (by simp [stageObs, hr]))
    have hp := pairsCostI_le_scan C' verts hdr lf n h Rmax
      (groupPairs C' verts v (closeAt C' v ms)) (closeAt C' v ms)
      (fun r hr => hb r (by simp [stageObs, popRecObs, hr]))
    simp only [stageCostI, stageCost, popRecCostI, popRecCost]
    omega

open Classical in
@[expose] noncomputable def p3CostI (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n lift : Nat) :
    List Nat → List Nat → MState → Nat
  | _, [], _ => 0
  | done, h :: r, ms =>
    1 + (if All h then stageCostI C' verts (hdrOf done) (lfOf done h) n h lift (clOf done h) ms
      else 0) +
      p3CostI All hdrOf lfOf clOf n lift (done ++ [h]) r
        (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)

open Classical in
@[expose] noncomputable def p3Obs (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n : Nat) :
    List Nat → List Nat → MState → List Nat
  | _, [], _ => []
  | done, h :: r, ms =>
    (if All h then stageObs C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else []) ++
      p3Obs All hdrOf lfOf clOf n (done ++ [h]) r
        (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)

open Classical in
theorem p3CostI_le_scan (All : Nat → Prop) (hdrOf : List Nat → Nat → Option Nat)
    (lfOf : List Nat → Nat → Nat → Nat) (clOf : List Nat → Nat → List Nat) (n lift Rmax : Nat) :
    ∀ (done r : List Nat) (ms : MState),
      (∀ x ∈ p3Obs C' verts All hdrOf lfOf clOf n done r ms, x ≤ Rmax) →
      p3CostI C' verts All hdrOf lfOf clOf n lift done r ms ≤
        p3Cost C' verts All hdrOf lfOf clOf n Rmax lift done r ms
  | _, [], _, _ => by simp [p3CostI, p3Cost]
  | done, h :: r, ms, hb => by
    have ih := p3CostI_le_scan All hdrOf lfOf clOf n lift Rmax (done ++ [h]) r
      (if All h then stageRec C' verts (hdrOf done) (lfOf done h) n h (clOf done h) ms else ms)
      (fun x hx => hb x (by simp [p3Obs, hx]))
    by_cases a : All h
    · have hs := stageCostI_le_scan C' verts (hdrOf done) (lfOf done h) n h lift Rmax (clOf done h) ms
        (fun x hx => hb x (by simp [p3Obs, a, hx]))
      simp only [p3CostI, p3Cost, if_pos a] at ih hs ⊢
      omega
    · simp only [p3CostI, p3Cost, if_neg a] at ih ⊢
      omega

end

/-! ### The branch costs -/

section
variable {C C' : NConf Nat} {verts O Oc : List Nat}

/-- Phase 3 on the dictionary, charging the records examined. -/
noncomputable abbrev delCost3I (C C' : NConf Nat) (verts O Oc : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F : Nat) (ms0 : MState) : Nat :=
  p3CostI C' verts All (fun done => mixMap C C' verts Oc done All M)
    (fun done h => p3Lift C C' verts Oc done All M h F F) clOf n F [] O
    (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))

/-- The records examined by Phase 3. -/
noncomputable abbrev delObs3 (C C' : NConf Nat) (verts O Oc : List Nat) (All : Nat → Prop)
    (M : Nat → Option Nat) (clOf : List Nat → Nat → List Nat) (n F : Nat) (ms0 : MState) :
    List Nat :=
  p3Obs C' verts All (fun done => mixMap C C' verts Oc done All M)
    (fun done h => p3Lift C C' verts Oc done All M h F F) clOf n [] O
    (p2Drop All (p2Typ (Flow.ofConfiguration C' verts) All ms0))

theorem delCost3I_le_scan (All : Nat → Prop) (M : Nat → Option Nat)
    (clOf : List Nat → Nat → List Nat) (n F Rmax : Nat) (ms0 : MState)
    (hb : ∀ r ∈ delObs3 C C' verts O Oc All M clOf n F ms0, r ≤ Rmax) :
    delCost3I C C' verts O Oc All M clOf n F ms0 ≤
      delCost3 C C' verts O Oc All M clOf n F Rmax ms0 :=
  p3CostI_le_scan C' verts All _ _ clOf n F Rmax [] O _ hb

end

end LNF.Irreducible
