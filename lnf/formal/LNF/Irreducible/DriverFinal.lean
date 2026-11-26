module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.ScanFreeDriver
public import LNF.Irreducible.DriverInvariants
import LNF.Irreducible.UpdateCasesTree
import LNF.Irreducible.ExactInvariants

public section

/-! L08 (paper claims: `alg:inc-driver`, `alg:dec-driver`, `thm:o5o6`, `inline:finite_graph`,
`inline:complete_insertion`, `inline:complete_deletion`).

* `inc_driver_invariantsI` / `dec_driver_invariantsI`: from an exact pre-state a scan-free costed
  run exists, and every such run ends in a state satisfying I1--I4 for the post-configuration within
  `driverBound` (`costBound` with scan `R_max + 1`, `R_max` the observed record incidences of the run,
  plus one header-chain step per written stage, `ChainCost`, plus the claim-list worklists), with no
  free parameter scan.
* `inc_update_universe` / `dec_update_universe`: the finite update universe -- every single-edge
  update over the finite vertex list `verts` with the backend contract falls in at least one of the
  driver's `IncStep`/`DecStep` cases (self, forward, non-tree, tree), and the driver then has a run.
* `nontree_delete_invariants`: the I1--I4 form of `thm:o5o6` (back and back-cross deletions).

The model is the restructured driver (FIXES I13--I16): the case guards below are the driver's
case split, not the artifact's literal dispatch order. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

theorem inc_driver_invariantsI (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (nex : ¬ C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (s : LState) (hs : Exact C verts Oc s) :
    (∃ Rmax s' k, IncCostI C C' verts O Oc x y P W Rmax s s' k) ∧
    ∀ Rmax s' k, IncCostI C C' verts O Oc x y P W Rmax s s' k → InvI1I4 C' verts O s' ∧
      k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W
        Rmax := by
  obtain ⟨ex, hall⟩ := inc_correct_costedI D B nex xv yv vnd P W hP hP' s hs
  refine ⟨ex, fun Rmax s' k r => ?_⟩
  obtain ⟨e, c⟩ := hall Rmax s' k r
  exact ⟨exact_invariants C' verts D.edgeIn D.parentIn D.memO D.sort e, c⟩

theorem dec_driver_invariantsI {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (vnd : verts.Nodup)
    (P W : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s) :
    (∃ Rmax s' k, DecCostI C C' verts O Oc x y top P W Rmax s s' k) ∧
    ∀ Rmax s' k, DecCostI C C' verts O Oc x y top P W Rmax s s' k → InvI1I4 C' verts O s' ∧
      k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W
        Rmax := by
  obtain ⟨e0, hall⟩ := dec_correct_costedI D B ex xv yv childIn vnd P W hP hP' s hs
  refine ⟨e0, fun Rmax s' k r => ?_⟩
  obtain ⟨e, c⟩ := hall Rmax s' k r
  exact ⟨exact_invariants C' verts D.edgeIn D.parentIn D.memO D.sort e, c⟩

/-- **The finite insertion universe.**  Over the finite vertex list `verts`, every single-edge
insertion allowed by the backend contract falls in a case of the driver (self edge, same-jungle
forward, same-jungle non-tree, or adopting tree edge), and the driver then has a run from every
state. -/
theorem inc_update_universe (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y) :
    (x = y ∨ (C'.jungle = C.jungle ∧ x ≠ y ∧ C.jungle.Anc x y) ∨
      (C'.jungle = C.jungle ∧ ¬ C.jungle.Anc x y) ∨ InsUpdate C C' x y) ∧
    ∀ s : LState, ∃ s', IncStep C C' verts O Oc x y s s' := by
  refine ⟨?_, fun s => inc_total D B s⟩
  by_cases e : x = y
  · exact Or.inl e
  rcases B.shape with hj | U
  · by_cases a : C.jungle.Anc x y
    · exact Or.inr (Or.inl ⟨hj, e, a⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hj, a⟩))
  · exact Or.inr (Or.inr (Or.inr U))

/-- **The finite deletion universe**: self edge, same-jungle forward, same-jungle non-tree (back or
back-cross), or tree-edge deletion; the driver then has a run from every state. -/
theorem dec_update_universe {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) :
    (x = y ∨ (C.jungle.parent y ≠ some x ∧ C'.jungle = C.jungle ∧ x ≠ y ∧ C.jungle.Anc x y) ∨
      (C.jungle.parent y ≠ some x ∧ C'.jungle = C.jungle ∧ ¬ C.jungle.Anc x y) ∨
      C.jungle.parent y = some x) ∧
    ∀ s : LState, ∃ s', DecStep C C' verts O Oc x y top s s' := by
  refine ⟨?_, fun s => dec_total D B ex xv yv childIn s⟩
  by_cases e : x = y
  · exact Or.inl e
  by_cases t : C.jungle.parent y = some x
  · exact Or.inr (Or.inr (Or.inr t))
  by_cases a : C.jungle.Anc x y
  · exact Or.inr (Or.inl ⟨t, B.nontree t, e, a⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨t, B.nontree t, a⟩))

/-- **`thm:o5o6` in the invariant form.**  A same-jungle non-tree deletion (back edge, or back-cross
edge out of a loop): the record walk, Phases 2--3 over the affected stages and the Phase-4 sweep leave
a state satisfying I1--I4 for the post-configuration. -/
theorem nontree_delete_invariants (D : P3Set C C' verts O O) (hj : C'.jungle = C.jungle)
    (he : ∀ a b, C'.edge a b ↔ removeEdge C.edge x y a b) (ex : C.edge x y)
    (xv : x ∈ verts) (yv : y ∈ verts) (na : ¬ C.jungle.Anc x y)
    (s : LState) (hs : Exact C verts O s)
    {l : List Nat} {M : Nat → Option Nat}
    (run : DetachRun (KK C verts O) C'.jungle (Aff C' x y) l M)
    (hl : ∀ v, Aff C' x y v → v ∈ l)
    (F : Nat) (hF : ∀ w ∈ verts, prk C'.jungle verts w < F) (n : Nat) (hn : 1 ≤ n)
    (nu : Nat) (hnu : prk C.jungle verts y ≤ nu)
    (H : Nat) (hH : ∀ c, Aff C' x y c → C'.jungle.Anc H c)
    (wl0 : List Nat) (hx : x ∈ wl0) (hwl : ∀ w ∈ wl0, w ∈ verts) (fuel : Nat)
    (hfuel : verts.length * (verts.length + verts.length + 1) + wl0.length ≤ fuel) :
    InvI1I4 C' verts O
      ⟨onVerts verts (regSweep C C' verts O O (Aff C' x y) M (fun _ => True) F
        (ntVisited C' verts H
          (ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F) n F nu s.ms) fuel wl0)),
       ntState C C' verts O x y M (popList C C' verts O (Aff C' x y) M F) n F nu s.ms⟩ :=
  exact_invariants C' verts D.edgeIn D.parentIn D.memO D.sort
    (nontree_delete_case D hj he ex xv yv na s hs run hl F hF n hn nu hnu H hH wl0 hx hwl fuel hfuel)

end

end LNF.Irreducible
