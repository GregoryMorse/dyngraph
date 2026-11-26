module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.DriverCost
import LNF.Irreducible.ExactInvariants

public section

/-! L08 second pass (paper claims: `alg:inc-driver`, `alg:dec-driver`, `thm:o5o6`, the update
postcondition I1--I4).

One theorem per direction: from an exact pre-state, a run of the driver exists, and every run ends
in a state satisfying the paper's invariants I1--I4 for the post-configuration, within `costBound`.
This composes `inc_correct_costed`/`dec_correct_costed` with `exact_invariants`.  The cost clause
inherits the `scan` parameter of those theorems (see the ledger caveat; the scan-free cost route is
`PropCostI`/`PopCostI`), so only the correctness clause is claimed free of it. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- The paper's I1--I4 for `s` and the post-configuration `C'`. -/
@[expose] def InvI1I4 (C' : NConf Nat) (verts O : List Nat) (s : LState) : Prop :=
  s.hdr = (KK C' verts O).hdr ∧
  (∀ v p, s.hdr v = some p → C'.jungle.Anc p v ∧ p ≠ v) ∧
  (∀ k ∈ verts, ∀ e f, s.ms.ent k e f ↔
    (e ≠ k ∧ LNF.LocalBody C'.edge (C'.jungle.Anc k) k e ∧ C'.edge f e ∧ ¬ C'.jungle.Anc k f)) ∧
  (∀ k ∈ verts, ∀ e f, s.ms.ent k e f → C'.jungle.Anc k e ∧ ¬ C'.jungle.Anc k f ∧ C'.edge f e) ∧
  (∀ k ∈ verts, s.ms.typ k = (KK C' verts O).typ k) ∧
  (∀ k ∈ verts, (s.ms.typ k = .irreducible ↔ ∃ e f, s.ms.ent k e f))

theorem inc_driver_invariants (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (nex : ¬ C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W scan : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (s : LState) (hs : Exact C verts Oc s) :
    (∃ s' k, IncCost C C' verts O Oc x y P W scan s s' k) ∧
    ∀ s' k, IncCost C C' verts O Oc x y P W scan s s' k → InvI1I4 C' verts O s' ∧
      k ≤ costBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W scan := by
  obtain ⟨ex, hall⟩ := inc_correct_costed D B nex xv yv vnd P W scan hP hP' s hs
  refine ⟨ex, fun s' k r => ?_⟩
  obtain ⟨e, c⟩ := hall s' k r
  exact ⟨exact_invariants C' verts D.edgeIn D.parentIn D.memO D.sort e, c⟩

theorem dec_driver_invariants {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (vnd : verts.Nodup)
    (P W scan : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P) (s : LState) (hs : Exact C verts Oc s) :
    (∃ s' k, DecCost C C' verts O Oc x y top P W scan s s' k) ∧
    ∀ s' k, DecCost C C' verts O Oc x y top P W scan s s' k → InvI1I4 C' verts O s' ∧
      k ≤ costBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W scan := by
  obtain ⟨e0, hall⟩ := dec_correct_costed D B ex xv yv childIn vnd P W scan hP hP' s hs
  refine ⟨e0, fun s' k r => ?_⟩
  obtain ⟨e, c⟩ := hall s' k r
  exact ⟨exact_invariants C' verts D.edgeIn D.parentIn D.memO D.sort e, c⟩

end

end LNF.Irreducible
