module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.CostSplit
public import LNF.Irreducible.Phase1Cost

public section

/-! L05 third pass (paper claim `irred:inline:per_term_cost`): the five-term split of the WHOLE update,
Phase 1 included.

`CostSplit` splits every driver branch; Phase 1 (the candidate collection, `phase1Run`) was left out, so
`X_path` was zero.  Here Phase 1 is split into the paper's terms, by an identity:

* `X_scan`  one unit per scanned vertex (its header test);
* `X_rec`   one unit per stored record examined (its ancestor test);
* `X_path`  the tree-path walks of the symptoms (`p1HdrWalk` for a header that lost ancestry,
  `p1RecWalk` for a record whose source left the subtree).

`phase1Parts_total` is the identity; `update_parts_ins`/`update_parts_del` give, for every instrumented
run, the whole update's cost (driver branch plus Phase 1) as the total of five-term `CostParts` that is
at most the conservative worst case of `prop:worst`.  `phase1Parts_xpath_le` bounds the path term by the
Phase-1 charge, `dispParts_xscan` states the dispatch's scan term (one per stage of the order). -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- the walk charged to a vertex whose header lost tree ancestry -/
@[expose] noncomputable def p1HdrWalk (K : CState) (J : NJungle Nat) (verts : List Nat) (k : Nat) : Nat :=
  match K.hdr k with
  | some p => if J.Anc p k then 0 else walkWork J verts k + walkWork J verts p
  | none => 0

open Classical in
/-- the walk charged to a record whose source left the subtree -/
@[expose] noncomputable def p1RecWalk (J : NJungle Nat) (verts : List Nat) (k : Nat) (r : Nat × Nat) : Nat :=
  if J.Anc k r.2 then 0 else walkWork J verts k + walkWork J verts r.2

theorem sum_map_one_add {α : Type} (l : List α) (f : α → Nat) :
    (l.map fun r => 1 + f r).sum = l.length + (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- `phase1Run`, regrouped: per scanned vertex a header test with its walk, and per record a test with
its walk. -/
theorem phase1Run_cons (K : CState) (J : NJungle Nat) (verts : List Nat) (k : Nat) (scan : List Nat) :
    phase1Run K J verts (k :: scan) =
      ((1 + p1HdrWalk K J verts k) +
        ((K.ent k).map fun r => 1 + p1RecWalk J verts k r).sum) + phase1Run K J verts scan := by
  unfold phase1Run
  simp only [List.map_cons, List.sum_cons]
  rfl

theorem phase1Run_nil (K : CState) (J : NJungle Nat) (verts : List Nat) :
    phase1Run K J verts [] = 0 := rfl

/-- **Phase 1 split into the paper's terms.** -/
@[expose] noncomputable def phase1Parts (K : CState) (J : NJungle Nat) (verts : List Nat) : List Nat → CostParts
  | [] => CostParts.zero
  | k :: scan =>
    (⟨(K.ent k).length, 0,
      p1HdrWalk K J verts k + ((K.ent k).map (p1RecWalk J verts k)).sum, 0, 1⟩ : CostParts).add
      (phase1Parts K J verts scan)

/-- **The split of Phase 1 is an identity.** -/
theorem phase1Parts_total (K : CState) (J : NJungle Nat) (verts : List Nat) :
    ∀ scan : List Nat, (phase1Parts K J verts scan).total = phase1Run K J verts scan
  | [] => rfl
  | k :: scan => by
    rw [phase1Run_cons, sum_map_one_add, ← phase1Parts_total K J verts scan]
    simp only [phase1Parts, CostParts.total_add]
    simp only [CostParts.total]
    omega

theorem phase1Parts_xscan (K : CState) (J : NJungle Nat) (verts : List Nat) :
    ∀ scan : List Nat, (phase1Parts K J verts scan).xscan = scan.length
  | [] => rfl
  | k :: scan => by
    simp only [phase1Parts, CostParts.add, List.length_cons, phase1Parts_xscan K J verts scan]
    omega

theorem phase1Parts_xrec (K : CState) (J : NJungle Nat) (verts : List Nat) :
    ∀ scan : List Nat, (phase1Parts K J verts scan).xrec = (scan.map fun k => (K.ent k).length).sum
  | [] => rfl
  | k :: scan => by
    simp only [phase1Parts, CostParts.add, List.map_cons, List.sum_cons,
      phase1Parts_xrec K J verts scan]

theorem phase1Parts_xpath (K : CState) (J : NJungle Nat) (verts : List Nat) :
    ∀ scan : List Nat, (phase1Parts K J verts scan).xpath =
      (scan.map fun k => p1HdrWalk K J verts k + ((K.ent k).map (p1RecWalk J verts k)).sum).sum
  | [] => rfl
  | k :: scan => by
    simp only [phase1Parts, CostParts.add, List.map_cons, List.sum_cons,
      phase1Parts_xpath K J verts scan]

/-- **The path term never exceeds the Phase-1 charge** `phase1Work` (two walks of at most `P` steps per
symptom, one symptom per scanned vertex and per record). -/
theorem phase1Parts_xpath_le (K : CState) (J : NJungle Nat) (verts : List Nat) (vnd : verts.Nodup)
    (P : Nat) (hP : ∀ w ∈ verts, prk J verts w < P) (scan : List Nat) :
    (phase1Parts K J verts scan).xpath ≤ phase1Work K P scan := by
  have a := phase1Run_le_phase1Work K J verts scan vnd P hP
  have b := phase1Parts_total K J verts scan
  simp only [CostParts.total] at b
  omega

/-- **The scan term is at most `n`** for a duplicate-free scan list of registered vertices. -/
theorem phase1Parts_xscan_le (K : CState) (J : NJungle Nat) (verts : List Nat) (scan : List Nat)
    (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts) :
    (phase1Parts K J verts scan).xscan ≤ verts.length := by
  rw [phase1Parts_xscan]
  exact nodup_length_le scan verts snd sv

/-! ### The dispatch's scan term -/

section
variable (verts : List Nat) (anc : Nat → Nat → Bool) (K : CState) (fuel lift : Nat)
  (env : Nat → Nat → MState → CollEnv)

/-- The claims of a stage charge no `X_scan`. -/
theorem claimsParts_xscan (g : Nat) :
    ∀ (L : List Nat) (ms : MState), (claimsParts verts anc K fuel lift env g L ms).xscan = 0
  | [], _ => rfl
  | v :: L, ms => by
    simp only [claimsParts, CostParts.add]
    rw [claimsParts_xscan g L]

open Classical in
/-- The dispatch charges exactly one `X_scan` unit per stage of the order. -/
theorem dispParts_xscan (A : Nat → Prop) (cl : Nat → List Nat) :
    ∀ (L : List Nat) (ms : MState),
      (dispParts verts anc K fuel lift env A cl L ms).xscan = L.length
  | [], _ => rfl
  | g :: L, ms => by
    by_cases a : A g
    · simp only [dispParts, ite_true, a, CostParts.add, List.length_cons,
        claimsParts_xscan verts anc K fuel lift env g (cl g) (markHdr ms g),
        dispParts_xscan A cl L (insClaim anc K fuel env g (cl g) (markHdr ms g))]
      omega
    · simp only [dispParts, a, ite_false, CostParts.add, List.length_cons,
        dispParts_xscan A cl L ms]
      omega

end

/-! ### The whole update -/

open Classical in
/-- The five-term parts of an insertion run, by branch: the parts are the named functions of the run
data of `CostSplit` (so the split below is not the trivial `⟨k, 0, 0, 0, 0⟩`). -/
def IncPartsOf (C C' : NConf Nat) (verts O Oc : List Nat) (x y : Nat) (s : LState)
    (pb : CostParts) : Prop :=
  (x = y ∧ pb = ⟨0, 0, 0, 0, 1⟩) ∨
  (∃ n, pb = fwdIncParts verts (Flow.ofConfiguration C verts).anc s.hdr x y n s.ms) ∨
  (∃ nu fuel n ks, pb = ((nontreeIncParts C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel n
      s.ms).add (ntChainParts C C' verts Oc (Flow.ofConfiguration C verts).anc x y nu fuel n s.ms)).add
      (claimParts C Oc x y ks)) ∨
  (∃ (M : Nat → Option Nat) (c F n : Nat) (lw : List Nat),
      pb = treeIncParts C C' verts O Oc y M c F n lw s.ms)

/-- The five-term parts of a deletion run, by branch (as `IncPartsOf`). -/
def DecPartsOf (C C' : NConf Nat) (verts O Oc : List Nat) (x y : Nat) (top : Option Nat)
    (s : LState) (pb : CostParts) : Prop :=
  (x = y ∧ pb = ⟨0, 0, 0, 0, 1⟩) ∨
  (∃ n, pb = fwdDecParts verts s.hdr x y n s.ms) ∨
  (∃ (M : Nat → Option Nat) (c F n nu H fuel : Nat) (wl0 : List Nat),
      pb = ntDecParts C C' verts Oc x y M c F n nu H fuel wl0 s.ms) ∨
  (∃ (M : Nat → Option Nat) (c F n fuel : Nat) (wl0 : List Nat),
      pb = treeDecParts C C' verts O Oc y top M c F n fuel wl0 s.ms)

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- Every insertion run's cost is the total of its branch's parts. -/
theorem IncCostI.parts_of {P W Rmax : Nat} {s s' : LState} {k : Nat}
    (r : IncCostI C C' verts O Oc x y P W Rmax s s' k) :
    ∃ pb, IncPartsOf C C' verts O Oc x y s pb ∧ k = pb.total := by
  rcases IncCostI.total_eq_parts r with ⟨e, hk⟩ | ⟨n, hk⟩ | ⟨nu, fuel, n, ks, hk⟩ | ⟨M, c, F, n, lw, hk⟩
  · exact ⟨⟨0, 0, 0, 0, 1⟩, Or.inl ⟨e, rfl⟩, by rw [hk]; rfl⟩
  · exact ⟨_, Or.inr (Or.inl ⟨n, rfl⟩), hk⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨nu, fuel, n, ks, rfl⟩)), hk⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨M, c, F, n, lw, rfl⟩)), hk⟩

/-- Every deletion run's cost is the total of its branch's parts. -/
theorem DecCostI.parts_of {top : Option Nat} {P W Rmax : Nat} {s s' : LState} {k : Nat}
    (r : DecCostI C C' verts O Oc x y top P W Rmax s s' k) :
    ∃ pb, DecPartsOf C C' verts O Oc x y top s pb ∧ k = pb.total := by
  rcases DecCostI.total_eq_parts r with ⟨e, hk⟩ | ⟨n, hk⟩ | ⟨M, c, F, n, nu, H, fuel, wl0, hk⟩ |
    ⟨M, c, F, n, fuel, wl0, hk⟩
  · exact ⟨⟨0, 0, 0, 0, 1⟩, Or.inl ⟨e, rfl⟩, by rw [hk]; rfl⟩
  · exact ⟨_, Or.inr (Or.inl ⟨n, rfl⟩), hk⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inl ⟨M, c, F, n, nu, H, fuel, wl0, rfl⟩)), hk⟩
  · exact ⟨_, Or.inr (Or.inr (Or.inr ⟨M, c, F, n, fuel, wl0, rfl⟩)), hk⟩

/-- **Insertion: the whole update's cost is the sum of its five terms and is at most the conservative
bound.**  For every instrumented insertion run and every Phase-1 scan list, the run plus Phase 1 equals the
total of the branch's `CostParts` (`IncPartsOf`: the named parts of `CostSplit`) added to Phase 1's,
and that total is at most
`60 (n² + m + (m + R_max) n R_max)`. -/
theorem update_parts_ins (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) (nex : ¬ C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P Rm : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : IncCostI C C' verts O Oc x y P 0 Rm s s' k)
    (J : NJungle Nat) (hJ : ∀ w ∈ verts, prk J verts w < P)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm) (hPn : P ≤ 2 * verts.length + 2)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    ∃ pb : CostParts, IncPartsOf C C' verts O Oc x y s pb ∧ k = pb.total ∧
      k + phase1Run (KK C verts Oc) J verts scan =
        (pb.add (phase1Parts (KK C verts Oc) J verts scan)).total ∧
      (pb.add (phase1Parts (KK C verts Oc) J verts scan)).total ≤
        60 * paperBound verts.length (edgeCount C' verts) Rm := by
  have bound := inc_paper_bound_run D B nex xv yv vnd P Rm hP s hs r J hJ scan snd sv hn hRm hPn hRpost hRpre
  obtain ⟨pb, hpb, e⟩ := IncCostI.parts_of r
  have p1 := phase1Parts_total (KK C verts Oc) J verts scan
  have hsum : (pb.add (phase1Parts (KK C verts Oc) J verts scan)).total =
      k + phase1Run (KK C verts Oc) J verts scan := by
    rw [CostParts.total_add, p1, ← e]
  exact ⟨pb, hpb, e, hsum.symm, by rw [hsum]; exact bound⟩

/-- **Deletion: the whole update's cost is the sum of its five terms and is at most the conservative
bound** (as `update_parts_ins`). -/
theorem update_parts_del {top : Option Nat} (D : P3Set C C' verts O Oc) (B : DecBackend C C' x y top)
    (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P Rm : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s)
    {s' : LState} {k : Nat} (r : DecCostI C C' verts O Oc x y top P 0 Rm s s' k)
    (J : NJungle Nat) (hJ : ∀ w ∈ verts, prk J verts w < P)
    (scan : List Nat) (snd : scan.Nodup) (sv : ∀ v ∈ scan, v ∈ verts)
    (hn : 1 ≤ verts.length) (hRm : 1 ≤ Rm) (hPn : P ≤ 2 * verts.length + 2)
    (hRpost : recSize (KK C' verts O) verts O ≤ Rm) (hRpre : recSize (KK C verts Oc) verts Oc ≤ Rm) :
    ∃ pb : CostParts, DecPartsOf C C' verts O Oc x y top s pb ∧ k = pb.total ∧
      k + phase1Run (KK C verts Oc) J verts scan =
        (pb.add (phase1Parts (KK C verts Oc) J verts scan)).total ∧
      (pb.add (phase1Parts (KK C verts Oc) J verts scan)).total ≤
        60 * paperBound verts.length (edgeCount C' verts) Rm := by
  have bound := dec_paper_bound_run D B ex xv yv vnd P Rm hP s hs r J hJ scan snd sv hn hRm hPn hRpost hRpre
  obtain ⟨pb, hpb, e⟩ := DecCostI.parts_of r
  have p1 := phase1Parts_total (KK C verts Oc) J verts scan
  have hsum : (pb.add (phase1Parts (KK C verts Oc) J verts scan)).total =
      k + phase1Run (KK C verts Oc) J verts scan := by
    rw [CostParts.total_add, p1, ← e]
  exact ⟨pb, hpb, e, hsum.symm, by rw [hsum]; exact bound⟩

end

end LNF.Irreducible
