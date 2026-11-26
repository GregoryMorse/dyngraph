module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.ConfigTie

public section

/-! The fallback switch with its tie discharged (`red:inline:fallback_switch`).

`CollapseFallback.fallback_insert/delete` take the tie between the reducible routine's input and the general
configuration (`FlowRep`, the encoding `enc`/`dec`, and `Oc` = its reverse preorder) as hypotheses.  Here the
reducible side is the canonical one, `tieInput C verts` (`ConfigTie.lean`), initialised by the actual static
program (`initializeMaintained`), so those hypotheses are **constructed**: the only assumption on the
pre-configuration is that the static collapse accepts it (it is HU-reducible), which is exactly the situation
in which the reducible routine is running at all.

The statement: from a configuration the reducible representation accepts, a reducible update that is
rejected publishes the old (exact) state, and the general driver then continues from it, ending `Exact` for
the post-configuration within the costed bound; no tie hypothesis remains. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal
open LNF.Reducible (CollapseInputs ConfigurationState MaintainedState reversePreorder
  ValidInput collapseGraph)

/-- The decoder of the canonical tie. -/
noncomputable def tieDec (verts : List Nat) (hne : verts ≠ []) (n : Nat) : TieV verts :=
  open Classical in
  if h : n ∈ verts then ⟨n, h⟩ else ⟨verts.head hne, List.head_mem hne⟩

theorem tieDec_enc (verts : List Nat) (hne : verts ≠ []) (v : TieV verts) :
    tieDec verts hne v.1 = v := by
  unfold tieDec
  simp [v.2]

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- **Fallback switch, insertion, tie discharged.** -/
theorem fallback_insert_tied (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (nex : ¬ C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (loops : MaintainedState (TieV verts))
    (init : LNF.Reducible.initializeMaintained (tieInput C verts parentIn) = some loops)
    (current : CollapseInputs (TieV verts)) (valid : ValidInput current)
    (source target : TieV verts) (moved : Option (List (TieV verts)))
    (contract : LNF.Reducible.InsertionReportContract (tieInput C verts parentIn) current source target
      moved)
    (nhu : ¬ HUreducible (collapseGraph current) none) :
    let before : ConfigurationState (TieV verts) := ⟨tieInput C verts parentIn, loops⟩
    let hne : verts ≠ [] := List.ne_nil_of_mem xv
    let oldInv := LNF.Reducible.initializeMaintained_invariant _ init
    (LNF.Reducible.insertReportedClient before current (tie_registered C verts parentIn)
        (tie_nodup C verts parentIn vnd) oldInv.1 source target moved contract).accepted = false ∧
    (LNF.Reducible.insertReportedClient before current (tie_registered C verts parentIn)
        (tie_nodup C verts parentIn vnd) oldInv.1 source target moved contract).snapshot = before ∧
    Exact C verts Oc (lstateOf before.input Subtype.val (tieDec verts hne) before.loops) ∧
    ((∃ Rmax s₁ k, IncCostI C C' verts O Oc x y P W Rmax
        (lstateOf before.input Subtype.val (tieDec verts hne) before.loops) s₁ k) ∧
      ∀ Rmax s₁ k, IncCostI C C' verts O Oc x y P W Rmax
        (lstateOf before.input Subtype.val (tieDec verts hne) before.loops) s₁ k →
          Exact C' verts O s₁ ∧
          k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W
            Rmax) := by
  intro before hne oldInv
  exact fallback_insert D B nex xv yv vnd P W hP hP' before current (tie_valid C verts parentIn) valid
    (tie_registered C verts parentIn) (tie_nodup C verts parentIn vnd) oldInv source target moved
    contract nhu Subtype.val (tieDec verts hne) (tieDec_enc verts hne) (tie_flowRep C verts parentIn)
    (tie_order C verts parentIn vnd Oc D.memOc D.sortc)

/-- **Fallback switch, deletion, tie discharged.** -/
theorem fallback_delete_tied {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (vnd : verts.Nodup)
    (P W : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    (loops : MaintainedState (TieV verts))
    (init : LNF.Reducible.initializeMaintained (tieInput C verts parentIn) = some loops)
    (current : CollapseInputs (TieV verts)) (valid : ValidInput current)
    (source target : TieV verts) (edge : (tieInput C verts parentIn).edge source target = true)
    (moved : Option (List (TieV verts)))
    (contract : LNF.Reducible.DeletionReportContract (tieInput C verts parentIn) current source target
      moved)
    (nhu : ¬ HUreducible (collapseGraph current) none) :
    let before : ConfigurationState (TieV verts) := ⟨tieInput C verts parentIn, loops⟩
    let hne : verts ≠ [] := List.ne_nil_of_mem xv
    let oldInv := LNF.Reducible.initializeMaintained_invariant _ init
    (LNF.Reducible.removeReportedClient before current (tie_valid C verts parentIn) valid
        (tie_registered C verts parentIn) (tie_nodup C verts parentIn vnd) oldInv source target edge
        moved contract).accepted = false ∧
    (LNF.Reducible.removeReportedClient before current (tie_valid C verts parentIn) valid
        (tie_registered C verts parentIn) (tie_nodup C verts parentIn vnd) oldInv source target edge
        moved contract).snapshot = before ∧
    (∃ nodes, moved = some nodes ∧ before.input.jungle.realTreeEdge source target) ∧
    Exact C verts Oc (lstateOf before.input Subtype.val (tieDec verts hne) before.loops) ∧
    ((∃ Rmax s₁ k, DecCostI C C' verts O Oc x y top P W Rmax
        (lstateOf before.input Subtype.val (tieDec verts hne) before.loops) s₁ k) ∧
      ∀ Rmax s₁ k, DecCostI C C' verts O Oc x y top P W Rmax
        (lstateOf before.input Subtype.val (tieDec verts hne) before.loops) s₁ k →
          Exact C' verts O s₁ ∧
          k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W
            Rmax) := by
  intro before hne oldInv
  exact fallback_delete D B ex xv yv childIn vnd P W hP hP' before current (tie_valid C verts parentIn)
    valid (tie_registered C verts parentIn) (tie_nodup C verts parentIn vnd) oldInv source target edge
    moved contract nhu Subtype.val (tieDec verts hne) (tieDec_enc verts hne)
    (tie_flowRep C verts parentIn) (tie_order C verts parentIn vnd Oc D.memOc D.sortc)

end

end LNF.Irreducible
