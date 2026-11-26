module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.ScanFreeTotal

public section

/-! L04 (paper claim `irred:prop:worst`): the composed bound inside the paper's closed form.

`ScanFreeDriver`/`ScanFreeTotal` bound every update by `driverBound n m R P W R_max` (`costBound`
with scan `R_max + 1`, plus the claim-list worklists of a back/cross insertion) plus the Phase-1
charge.  Here the paper's own parameters are instantiated: `R_max` bounds the stored record
incidences during the operation (so the record sizes `R`, `R_pre` of the post- and pre-state collapse
are at most `R_max`, and so is every vertex's record count), the climb fuel `P` bounds the preorder
*ranks* (`prk`, `PreRank`), so `P = n` always works (`prk_lt_length`) whatever the DFS timestamps are
(a shared pre/post clock, or sparse order-maintenance labels), and the one-level walks of FIXES I16
give `W = 0`.  The arithmetic is stated for any `P ≤ 2n + 2`; `nontree_insert_paper_bound_n` and
`inc_paper_bound_n`/`dec_paper_bound_n` (`Phase1Cost`) instantiate `P = n` and carry no clock
hypothesis.
The walks' header-chain steps are charged too (`ChainCost`): the bounds carry `scan = R_max + 1`.
`worst_arith` covers the whole sum (`driverBound` and the Phase-1 charge).
`worst_arith`: the total is at most `60 · (n² + m + (m + R_max)·n·R_max)`, for `n, R_max ≥ 1`
(`R_max = 0` updates are delegated to the reducible routine, `irred:inline:zero_record_cost`).
`inc_paper_bound`/`dec_paper_bound`/`nontree_insert_paper_bound` apply it to the drivers.  Together with
`n²+m+(m+R_max)nR_max ≤ n²+m+n³m²`-type absorption of `R_max ≤ nm` (`irred:prop:space`) this is the
stated `O(n² + m + (m+R_max) n R_max)`, excluding the DFS backend's repair. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- The paper's closed form, with explicit constants. -/
@[expose] def paperBound (n m Rm : Nat) : Nat := n * n + m + (m + Rm) * n * Rm

theorem worst_arith (nV m R R2 Rm P : Nat) (h1 : 1 ≤ nV) (h2 : 1 ≤ Rm) (hR : R ≤ Rm) (hR2 : R2 ≤ Rm)
    (hP : P ≤ 2 * nV + 2) :
    1 + P * (Rm + 1) + 6 * (nV * (P + 1)) + (m + R) * (3 + 2 * P + (0 + 1) * (Rm + 1)) +
        (nV * (1 + nV + Rm) + (m + R)) + (nV + R2) * (1 + 2 * (P + 1)) ≤
      60 * paperBound nV m Rm := by
  unfold paperBound
  have hS1 : 0 < m + Rm := by omega
  have hnv : 0 < nV := h1
  have hrm : 0 < Rm := h2
  have hSn : (m + Rm) * nV ≤ (m + Rm) * nV * Rm := Nat.le_mul_of_pos_right _ hrm
  have hS0 : m + Rm ≤ (m + Rm) * nV := Nat.le_mul_of_pos_right _ hnv
  have hSR : (m + Rm) * Rm ≤ (m + Rm) * nV * Rm := Nat.mul_le_mul_right Rm hS0
  have hnR : nV * Rm ≤ (m + Rm) * nV * Rm := by
    have a := Nat.le_mul_of_pos_right (nV * Rm) hS1
    have e : (m + Rm) * nV * Rm = nV * Rm * (m + Rm) := by
      simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
    rw [e]; exact a
  have hRn : Rm ≤ nV * Rm := Nat.le_mul_of_pos_left Rm hnv
  have hn2 : nV ≤ nV * nV := Nat.le_mul_self nV
  have c : Rm * nV = nV * Rm := Nat.mul_comm _ _
  have b1 : P * (Rm + 1) ≤ 2 * (nV * Rm) + 2 * Rm + 2 * nV + 2 := by
    have := Nat.mul_le_mul_right Rm hP
    simp only [Nat.add_mul, Nat.mul_assoc] at this
    rw [Nat.mul_succ]
    omega
  have b2 : nV * (P + 1) ≤ 2 * (nV * nV) + 3 * nV :=
    calc nV * (P + 1) ≤ nV * (2 * nV + 3) := Nat.mul_le_mul_left nV (by omega)
      _ = 2 * (nV * nV) + 3 * nV := by
          have e : nV * (2 * nV) = 2 * (nV * nV) := Nat.mul_left_comm nV 2 nV
          rw [Nat.mul_add]; omega
  have b4 : (m + R) * (3 + 2 * P + (0 + 1) * (Rm + 1)) ≤
      8 * (m + Rm) + 4 * ((m + Rm) * nV) + (m + Rm) * Rm :=
    calc (m + R) * (3 + 2 * P + (0 + 1) * (Rm + 1)) ≤ (m + Rm) * (8 + (nV + nV + nV + nV) + Rm) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 8 * (m + Rm) + 4 * ((m + Rm) * nV) + (m + Rm) * Rm := by
          simp only [Nat.mul_add]; omega
  have b5 : nV * (1 + nV + Rm) = nV + nV * nV + nV * Rm := by
    simp only [Nat.mul_add, Nat.mul_one]
  have b6 : (nV + R2) * (1 + 2 * (P + 1)) ≤ 4 * (nV * nV) + 7 * nV + 4 * (nV * Rm) + 7 * Rm :=
    calc (nV + R2) * (1 + 2 * (P + 1)) ≤ (nV + Rm) * (nV + nV + nV + nV + 7) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 4 * (nV * nV) + 7 * nV + 4 * (nV * Rm) + 7 * Rm := by
          simp only [Nat.add_mul, Nat.mul_add]; omega
  rw [b5]
  omega

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- **Insertion, paper form.**  With `R_max ≥ 1` bounding the record incidences of the pre- and
post-state collapse, climb fuel `P ≤ 2n + 2` bounding the preorder ranks (`P = n` always does,
`inc_paper_bound_n`) and one-level walks (`W = 0`), every instrumented
insertion run plus the Phase-1 charge of any scan list costs at most `60 (n² + m + (m+R_max) n R_max)`. -/
theorem inc_paper_bound (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P Rm : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : IncCostI C C' verts O Oc x y P 0 Rm s s' k)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm) (hPn : P ≤ 2 * verts.length + 2)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    k + phase1Work (KK C verts Oc) P scan ≤ 60 * paperBound verts.length (edgeCount C' verts) Rm := by
  have a := inc_total_costI D B nex xv yv vnd P 0 Rm hP s hs r scan snd sv
  have b := worst_arith verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O)
    (recSize (KK C verts Oc) verts Oc) Rm P hn hRm hRpost hRpre hPn
  unfold driverBound costBound at a
  omega

/-- **Deletion, paper form** (as `inc_paper_bound`). -/
theorem dec_paper_bound {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P Rm : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : DecCostI C C' verts O Oc x y top P 0 Rm s s' k)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm) (hPn : P ≤ 2 * verts.length + 2)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    k + phase1Work (KK C verts Oc) P scan ≤ 60 * paperBound verts.length (edgeCount C' verts) Rm := by
  have a := dec_total_costI D B ex xv yv vnd P 0 Rm hP s hs r scan snd sv
  have b := worst_arith verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O)
    (recSize (KK C verts Oc) verts Oc) Rm P hn hRm hRpost hRpre hPn
  unfold driverBound costBound at a
  omega

open Classical in
/-- **Back/cross insertion with its claim lists, paper form.**  Pre-pass walk, dispatch and every
stage's claim-list worklist together cost at most `60 (n² + m + (m+R_max) n R_max)` when `nu` and the
climb fuel bound the preorder ranks and are at most `2n + 2` (`n` always does,
`nontree_insert_paper_bound_n`) and the dispatch walks are one level. -/
theorem nontree_insert_paper_bound (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts O s) (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (n : Nat) (hn : ∀ w ∈ verts, prk C'.jungle verts w < n) (Rm : Nat)
    (hRpre : recSize (KK C verts O) verts O ≤ Rm) (hRpost : recSize (KK C' verts O) verts O ≤ Rm)
    (ks : Nat → Nat) (cl : Nat → List Nat)
    (hrun : ∀ g ∈ O, Aff C x y g → RunC (realEmit C C' verts O x y n g) (fun _ => 0)
      (realSeeds C C' verts O x y n g, []) ([], cl g) (ks g))
    (h1 : 1 ≤ verts.length) (hRm : 1 ≤ Rm) (hnu' : nu ≤ 2 * verts.length + 2)
    (hn' : n ≤ 2 * verts.length + 2) :
    insCostI C C' verts O (Flow.ofConfiguration C verts).anc x y nu 0 n s.ms +
        insChainI C C' verts O (Flow.ofConfiguration C verts).anc x y nu 0 n s.ms +
        ((O.filter fun g => decide (Aff C x y g)).map ks).sum ≤
      60 * paperBound verts.length (edgeCount C' verts) Rm := by
  have rc : ∀ v ∈ verts, recCount (KK C verts O) verts v ≤ Rm := fun v hv =>
    Nat.le_trans (recCount_le_recSize _ verts O ((D.memO v).mpr hv)) hRpre
  have rc' : ∀ v ∈ verts, recCount (KK C' verts O) verts v ≤ Rm := fun v hv =>
    Nat.le_trans (recCount_le_recSize _ verts O ((D.memO v).mpr hv)) hRpost
  have a := nontree_insert_total_cost D hj he nex xv yv na vnd s hs nu hnu 0 n hn Rm rc rc' ks cl hrun
  have b := worst_arith verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O)
    (recSize (KK C verts O) verts O) Rm (2 * verts.length + 2) h1 hRm hRpost hRpre (Nat.le_refl _)
  have ol := order_length D vnd
  have t1 : nu * (Rm + 1) ≤ (2 * verts.length + 2) * (Rm + 1) := Nat.mul_le_mul_right _ hnu'
  have t1' : nu * (Rm + 1) = nu * Rm + nu := Nat.mul_succ nu Rm
  have t2 : (edgeCount C' verts + recSize (KK C' verts O) verts O) * (n + (0 + 1) * Rm) +
      (edgeCount C' verts + recSize (KK C' verts O) verts O) * (0 + 1) ≤
      (edgeCount C' verts + recSize (KK C' verts O) verts O) *
        (3 + 2 * (2 * verts.length + 2) + (0 + 1) * (Rm + 1)) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ (by omega)
  have t3 : O.length * (1 + verts.length + Rm) ≤ verts.length * (1 + verts.length + Rm) :=
    Nat.mul_le_mul_right _ ol
  have t4 : verts.length ≤ 6 * (verts.length * (2 * verts.length + 2 + 1)) := by
    have := Nat.le_mul_of_pos_right verts.length (show 0 < 2 * verts.length + 2 + 1 by omega)
    omega
  omega

open Classical in
/-- **Back/cross insertion, paper form, fuel `n`** (`irred:prop:worst`): the claim-list run with
pre-pass and climb fuel `n = |verts|`; no hypothesis on the DFS timestamps remains. -/
theorem nontree_insert_paper_bound_n (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ insertEdge C.edge x y a b) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y) (vnd : verts.Nodup)
    (s : LState) (hs : Exact C verts O s) (Rm : Nat)
    (hRpre : recSize (KK C verts O) verts O ≤ Rm) (hRpost : recSize (KK C' verts O) verts O ≤ Rm)
    (ks : Nat → Nat) (cl : Nat → List Nat)
    (hrun : ∀ g ∈ O, Aff C x y g → RunC (realEmit C C' verts O x y verts.length g) (fun _ => 0)
      (realSeeds C C' verts O x y verts.length g, []) ([], cl g) (ks g))
    (h1 : 1 ≤ verts.length) (hRm : 1 ≤ Rm) :
    insCostI C C' verts O (Flow.ofConfiguration C verts).anc x y verts.length 0 verts.length s.ms +
        insChainI C C' verts O (Flow.ofConfiguration C verts).anc x y verts.length 0 verts.length s.ms +
        ((O.filter fun g => decide (Aff C x y g)).map ks).sum ≤
      60 * paperBound verts.length (edgeCount C' verts) Rm :=
  nontree_insert_paper_bound D hj he nex xv yv na vnd s hs verts.length (prk_le_length _ _ y)
    verts.length (fun _ hw => prk_lt_length _ _ hw) Rm hRpre hRpost ks cl hrun h1 hRm
    (by omega) (by omega)

end

end LNF.Irreducible
