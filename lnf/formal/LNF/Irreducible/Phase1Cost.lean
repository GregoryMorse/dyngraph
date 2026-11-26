module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.PaperBound

public section

/-! L04 (paper claim `irred:prop:worst`, `irred:alg:reparent` Phase 1): the instrumented count of the
Phase-1 candidate collection, replacing the stipulated charge `phase1Work`.

The program of Phase 1 (`Phase1AllOn`) visits every scanned vertex `k`: one header test (and, when
the header link lost tree ancestry, the two tree-path walks from `k` and from its header to their
nearest common ancestor), and for each stored record `(w, v)` of `k` one ancestor test (adding `w`) and,
when `v` left `T(k)`, the two tree-path walks from `k` and from `v`.  A walk from `a` to the nearest
common ancestor visits only ancestors of `a`, so it takes at most `walkWork J verts a` steps, the
number of vertices of `verts` that are ancestors of `a`.  Computational model: unit cost per test and
per walk step.

`walkWork_le`: a walk is at most `P` steps when `P` bounds the preorder ranks (ranks of listed
vertices are distinct, `prk_inj`).  `phase1Run_le_phase1Work` bounds the instrumented count by the
charge of `ScanFreeTotal`, so `phase1_work_le`, `inc_paper_bound` and `dec_paper_bound` apply to it:
`inc_paper_bound_run`, `dec_paper_bound_run`.  With the fuel `P = n = |verts|`, which bounds every
preorder rank (`prk_lt_length`), the clock hypotheses disappear: `inc_paper_bound_n`,
`dec_paper_bound_n` (`irred:prop:worst` without any assumption on the DFS timestamps). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- The steps of a tree-path walk from `a` (at most): the ancestors of `a` among `verts`. -/
@[expose] noncomputable def walkWork (J : NJungle Nat) (verts : List Nat) (a : Nat) : Nat :=
  (verts.filter fun h => decide (J.Anc h a)).length

theorem walkWork_le (J : NJungle Nat) (verts : List Nat) (vnd : verts.Nodup) (P : Nat)
    (hP : ∀ w ∈ verts, prk J verts w < P) (a : Nat) : walkWork J verts a ≤ P := by
  classical
  unfold walkWork
  have nd : ((verts.filter fun h => decide (J.Anc h a)).map fun h => prk J verts h).Nodup := by
    refine List.Pairwise.map (fun h => prk J verts h) (fun _ _ h => h)
      (List.Pairwise.imp_of_mem (fun {u v} hu hv hne e =>
        hne (prk_inj J verts (List.mem_filter.mp hu).1 (List.mem_filter.mp hv).1 e))
        (vnd.filter (fun h => decide (J.Anc h a))))
  have := nodup_length_le _ (List.range P) nd (fun r hr => by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hr
    exact List.mem_range.mpr (hP h (List.mem_filter.mp hh).1))
  simpa using this

open Classical in
/-- **Phase 1, instrumented.**  The work of the candidate collection over the scan list `scan`. -/
@[expose] noncomputable def phase1Run (K : CState) (J : NJungle Nat) (verts scan : List Nat) : Nat :=
  (scan.map fun k =>
    (1 + (match K.hdr k with
      | some p => if J.Anc p k then 0 else walkWork J verts k + walkWork J verts p
      | none => 0)) +
    ((K.ent k).map fun r =>
      1 + (if J.Anc k r.2 then 0 else walkWork J verts k + walkWork J verts r.2)).sum).sum

theorem phase1Run_le_phase1Work (K : CState) (J : NJungle Nat) (verts scan : List Nat)
    (vnd : verts.Nodup) (P : Nat) (hP : ∀ w ∈ verts, prk J verts w < P) :
    phase1Run K J verts scan ≤ phase1Work K P scan := by
  classical
  unfold phase1Run phase1Work
  refine sum_map_le_of_mem scan _ _ (fun k _ => ?_)
  have wk := walkWork_le J verts vnd P hP
  have h1 : (1 + (match K.hdr k with
      | some p => if J.Anc p k then 0 else walkWork J verts k + walkWork J verts p
      | none => 0)) ≤ phase1Step P := by
    unfold phase1Step
    cases K.hdr k with
    | none => simp
    | some p =>
      simp only []
      by_cases a : J.Anc p k
      · simp [a]
      · simp only [a, ite_false]
        have := wk k; have := wk p
        omega
  have h2 : ((K.ent k).map fun r =>
      1 + (if J.Anc k r.2 then 0 else walkWork J verts k + walkWork J verts r.2)).sum ≤
        (K.ent k).length * phase1Step P := by
    have : ∀ l : List (Nat × Nat), (l.map fun r =>
        1 + (if J.Anc k r.2 then 0 else walkWork J verts k + walkWork J verts r.2)).sum ≤
          l.length * phase1Step P := by
      intro l
      induction l with
      | nil => simp
      | cons r l ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        have : 1 + (if J.Anc k r.2 then 0 else walkWork J verts k + walkWork J verts r.2) ≤
            phase1Step P := by
          unfold phase1Step
          by_cases a : J.Anc k r.2
          · simp [a]
          · simp only [a, ite_false]
            have := wk k; have := wk r.2
            omega
        omega
    exact this _
  omega

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- **Insertion, paper form, instrumented Phase 1.** -/
theorem inc_paper_bound_run (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P Rm : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : IncCostI C C' verts O Oc x y P 0 Rm s s' k)
    (J : NJungle Nat) (hJ : ∀ w ∈ verts, prk J verts w < P)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm) (hPn : P ≤ 2 * verts.length + 2)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    k + phase1Run (KK C verts Oc) J verts scan ≤ 60 * paperBound verts.length (edgeCount C' verts) Rm := by
  have a := inc_paper_bound D B nex xv yv vnd P Rm hP s hs r scan snd sv hn hRm hPn hRpost hRpre
  have b := phase1Run_le_phase1Work (KK C verts Oc) J verts scan vnd P hJ
  omega

/-- **Deletion, paper form, instrumented Phase 1.** -/
theorem dec_paper_bound_run {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P Rm : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : DecCostI C C' verts O Oc x y top P 0 Rm s s' k)
    (J : NJungle Nat) (hJ : ∀ w ∈ verts, prk J verts w < P)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm) (hPn : P ≤ 2 * verts.length + 2)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    k + phase1Run (KK C verts Oc) J verts scan ≤ 60 * paperBound verts.length (edgeCount C' verts) Rm := by
  have a := dec_paper_bound D B ex xv yv vnd P Rm hP s hs r scan snd sv hn hRm hPn hRpost hRpre
  have b := phase1Run_le_phase1Work (KK C verts Oc) J verts scan vnd P hJ
  omega

/-- **Insertion, paper form, `P = n`** (`irred:prop:worst`).  The run is the instrumented insertion
with climb fuel `n = |verts|`; no hypothesis on the DFS timestamps remains: every preorder rank is
below `n`.  The remaining hypotheses are structural (`n ≥ 1`; `R_max ≥ 1`, the `R_max = 0` case
being delegated to the reducible routine) or define `R_max` (it bounds both record sizes). -/
theorem inc_paper_bound_n (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (Rm : Nat)
    (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : IncCostI C C' verts O Oc x y verts.length 0 Rm s s' k)
    (J : NJungle Nat) (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    k + phase1Run (KK C verts Oc) J verts scan ≤ 60 * paperBound verts.length (edgeCount C' verts) Rm :=
  inc_paper_bound_run D B nex xv yv vnd verts.length Rm (fun _ hw => prk_lt_length _ _ hw) s hs r
    J (fun _ hw => prk_lt_length _ _ hw) scan snd sv hn hRm (by omega) hRpost hRpre

/-- **Deletion, paper form, `P = n`** (as `inc_paper_bound_n`). -/
theorem dec_paper_bound_n {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (Rm : Nat)
    (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : DecCostI C C' verts O Oc x y top verts.length 0 Rm s s' k)
    (J : NJungle Nat) (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    k + phase1Run (KK C verts Oc) J verts scan ≤ 60 * paperBound verts.length (edgeCount C' verts) Rm :=
  dec_paper_bound_run D B ex xv yv vnd verts.length Rm (fun _ hw => prk_lt_length _ _ hw) s hs r
    J (fun _ hw => prk_lt_length _ _ hw) scan snd sv hn hRm (by omega) hRpost hRpre

end

end LNF.Irreducible
