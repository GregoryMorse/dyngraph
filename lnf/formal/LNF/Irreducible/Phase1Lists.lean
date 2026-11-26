module

public import LNF.Irreducible.Phase1Collect

public section

/-! L03 (paper claim: `alg:reparent`, Phase 1 candidate collection, with the cost of the scan).

List-valued form of `phase1Program` over the finite vertex list `verts`: the collected candidates
are exactly the vertices satisfying the Phase-1 predicate, each once, and producing the list takes
one test per scanned vertex (`verts.length` in the abstract model).  The scan source of the paper
(`dom loopEntries ∩ T(top)`, a subset of `verts`) is bounded by the same length.  This is the
declarative-to-list bridge; it does not model the tree-path walks' step counts, which remain the
residual for the cost row. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

open Classical in
/-- The candidates of Phase 1 as a list over `verts`. -/
noncomputable def phase1List (mode : ScanMode) (K : CState) (J : NJungle Nat) (top : Option Nat)
    (verts : List Nat) : List Nat :=
  verts.filter fun h => decide (phase1Program mode K J top h)

theorem mem_phase1List (mode : ScanMode) (K : CState) (J : NJungle Nat) (top : Option Nat)
    (verts : List Nat) (h : Nat) :
    h ∈ phase1List mode K J top verts ↔ h ∈ verts ∧ phase1Program mode K J top h := by
  classical
  unfold phase1List
  rw [List.mem_filter, decide_eq_true_iff]

theorem phase1List_nodup (mode : ScanMode) (K : CState) (J : NJungle Nat) (top : Option Nat)
    (verts : List Nat) (nd : verts.Nodup) : (phase1List mode K J top verts).Nodup :=
  List.Pairwise.filter _ nd

/-- One test per vertex of `verts`: the candidate list never exceeds the scan list. -/
theorem phase1List_length_le (mode : ScanMode) (K : CState) (J : NJungle Nat) (top : Option Nat)
    (verts : List Nat) : (phase1List mode K J top verts).length ≤ verts.length :=
  List.length_filter_le _ _

end LNF.Irreducible
