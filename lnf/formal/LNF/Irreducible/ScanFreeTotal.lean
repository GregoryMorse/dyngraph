module

import LNF.Irreducible.PreRank
import LNF.Irreducible.ClaimListCost
public import LNF.Irreducible.ScanFreeDriver
import LNF.Irreducible.Phase1Lists

public section

/-! L04 (paper claims: `irred:prop:worst`, `irred:alg:reparent` Phase 1, `irred:inline:record_size_definition`):
the two charges the scan-free driver bound did not include, and their sum with it.

* **Claim-list worklists** of the back/cross insertion dispatch: `nontree_insert_total_cost` adds
  `claim_list_cost` (`ClaimListCost.lean`) to `nontree_insert_costI`, so the pre-pass, the dispatch and
  the worklist pops that compute every affected stage's claim list cost at most
  `nu·R_max + |O| + (m+R)(n + (fuel+1)R_max) + |O|(1 + n + R_max) + (m+R)`.
* **Phase 1 candidate collection** (`phase1Work`): one header test per scanned vertex and, per stored
  record `(w, v)` of a scanned vertex, one ancestor test plus the two tree-path walks to `nca`, each
  walk bounded by `P + 1` steps (the model of `DriverCost`: `P` bounds the preorder numbers, so a walk
  stops within `P` steps).  `phase1_work_le`: over a duplicate-free scan inside `verts`, at most
  `(n + R)(1 + 2(P+1))`, `R` the record size of the scanned state.
* `inc_total_costI`/`dec_total_costI`: every instrumented run plus the Phase-1 charge of any scan list
  is at most `costBound + (n + R_pre)(3 + 2P)`.

Computational model as in `ItemizedCost`/`DriverCost`: unit cost per record examined, per stage, per
climb or walk step and per worklist pop; the DFS backend and the delegated reducible routine are
excluded by the statement (`irred:inline:zero_record_cost`, `WorstCase.worst_case_update`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-! ### Records stored at a vertex, for any configuration -/

theorem collapse_ent_length_le (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a))) (v : Nat) :
    ((KK C verts O).ent v).length ≤ recCount (KK C verts O) verts v := by
  classical
  unfold recCount
  refine length_le_countP_pairs _ ?_ ?_
  · exact ent_nodup_foldl (Flow.ofConfiguration C verts) O CState.init (fun _ => List.nodup_nil) v
  · intro p hp
    have e := fin_ent_edge (ofConfiguration_good C verts edgeIn parentIn) memO sort hp
    exact edgeIn p.1 p.2 ((ofConfiguration_edge C verts p.1 p.2).mp e)

/-! ### Phase 1 -/

/-- The charge of one walk or test of Phase 1: `1 + 2(P+1)`. -/
@[expose] def phase1Step (P : Nat) : Nat := 1 + 2 * (P + 1)

/-- **Phase 1's work** over the scan list: per scanned vertex one header test and (for a broken
link) two tree-path walks, and per stored record one ancestor test and two tree-path walks. -/
@[expose] def phase1Work (K : CState) (P : Nat) (scan : List Nat) : Nat :=
  (scan.map fun k => phase1Step P + (K.ent k).length * phase1Step P).sum

theorem phase1Work_eq (K : CState) (P : Nat) (scan : List Nat) :
    phase1Work K P scan =
      scan.length * phase1Step P + (scan.map fun k => (K.ent k).length).sum * phase1Step P := by
  unfold phase1Work
  induction scan with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_mul] at ih ⊢
    omega

/-- **Phase 1 costs `(n + R)(1 + 2(P+1))`**, `R` the record size of the scanned collapse. -/
theorem phase1_work_le (C : NConf Nat) (verts O : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    (vnd : verts.Nodup) (P : Nat) (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts) :
    phase1Work (KK C verts O) P scan ≤
      (verts.length + recSize (KK C verts O) verts O) * (1 + 2 * (P + 1)) := by
  rw [phase1Work_eq]
  have l1 : scan.length ≤ verts.length := nodup_length_le scan verts snd sv
  have s1 : (scan.map fun k => ((KK C verts O).ent k).length).sum ≤
      (scan.map (recCount (KK C verts O) verts)).sum :=
    sum_map_le_of_mem scan _ _ (fun k _ => collapse_ent_length_le C verts O edgeIn parentIn memO sort k)
  have s2 := sum_le_of_nodup_subset (recCount (KK C verts O) verts) scan verts snd sv
  have s3 := sum_le_of_nodup_subset (recCount (KK C verts O) verts) verts O vnd
    (fun v hv => (memO v).mpr hv)
  have s4 : (O.map (recCount (KK C verts O) verts)).sum = recSize (KK C verts O) verts O := rfl
  have a1 : scan.length * phase1Step P ≤ verts.length * phase1Step P := Nat.mul_le_mul_right _ l1
  have a2 : (scan.map fun k => ((KK C verts O).ent k).length).sum * phase1Step P ≤
      recSize (KK C verts O) verts O * phase1Step P := Nat.mul_le_mul_right _ (by omega)
  have e : phase1Step P = 1 + 2 * (P + 1) := rfl
  rw [Nat.add_mul, ← e]
  omega

/-! ### The driver bounds with the extra charges -/

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

theorem inc_total_costI (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W Rmax : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : IncCostI C C' verts O Oc x y P W Rmax s s' k)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts) :
    k + phase1Work (KK C verts Oc) P scan ≤
      driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W Rmax +
        (verts.length + recSize (KK C verts Oc) verts Oc) * (1 + 2 * (P + 1)) :=
  Nat.add_le_add (inc_cost_leI D B nex xv yv vnd P W Rmax hP s hs r)
    (phase1_work_le C verts Oc D.edgeIn' D.parentIn' D.memOc D.sortc vnd P scan snd sv)

theorem dec_total_costI {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W Rmax : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : DecCostI C C' verts O Oc x y top P W Rmax s s' k)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts) :
    k + phase1Work (KK C verts Oc) P scan ≤
      driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W Rmax +
        (verts.length + recSize (KK C verts Oc) verts Oc) * (1 + 2 * (P + 1)) :=
  Nat.add_le_add (dec_cost_leI D B ex xv yv vnd P W Rmax hP s hs r)
    (phase1_work_le C verts Oc D.edgeIn' D.parentIn' D.memOc D.sortc vnd P scan snd sv)

open Classical in
/-- **The back/cross insertion with its claim-list worklists charged**, and the header-chain steps of
its walks (`insChainI`). -/
theorem nontree_insert_total_cost (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts O s) (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (fuel n : Nat) (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (Rmax : Nat)
    (hRpre : ∀ v ∈ verts, recCount (KK C verts O) verts v ≤ Rmax)
    (hRpost : ∀ v ∈ verts, recCount (KK C' verts O) verts v ≤ Rmax)
    (ks : Nat → Nat) (cl : Nat → List Nat)
    (hrun : ∀ g ∈ O, Aff C x y g → RunC (realEmit C C' verts O x y n g) (fun _ => 0)
      (realSeeds C C' verts O x y n g, []) ([], cl g) (ks g)) :
    insCostI C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel n s.ms +
        insChainI C C' verts O (Flow.ofConfiguration C verts).anc x y nu fuel n s.ms +
        ((O.filter fun g => decide (Aff C x y g)).map ks).sum ≤
      nu * Rmax + O.length +
        (edgeCount C' verts + recSize (KK C' verts O) verts O) * (n + (fuel + 1) * Rmax) +
      (nu + (edgeCount C' verts + recSize (KK C' verts O) verts O) * (fuel + 1)) +
      (O.length * (1 + verts.length + Rmax) +
        (edgeCount C' verts + recSize (KK C' verts O) verts O)) :=
  Nat.add_le_add (Nat.add_le_add
    (nontree_insert_costI D hj he nex xv yv na vnd s hs nu hnu fuel n hn Rmax hRpre hRpost)
    (nontree_insert_chainI D hj he nex xv yv na vnd s hs nu hnu fuel n hn))
    (claim_list_cost (insSet_of D hj he xv yv na) vnd n hn Rmax hRpost ks cl hrun)

end

end LNF.Irreducible
