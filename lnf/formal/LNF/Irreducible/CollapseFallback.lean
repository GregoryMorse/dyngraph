module

import LNF.Irreducible.PreRank
public import LNF.Irreducible.CollapseDelegation
public import LNF.Irreducible.CompleteUpdate
public import LNF.Irreducible.RecordSize
public import LNF.Irreducible.ScanFreeDriver

public section

/-! L09: the reducible routine's accepted and rejected outcomes as general-driver states
(`irred:inline:reducible_delegation`, `red:inline:fallback_switch`).

* `delegation_insert` / `delegation_delete`: on an HU-reducible result, the state the reducible routine
  publishes is the irreducible `Exact` state of the post-configuration.
* `fallback_insert` / `fallback_delete`: when the reducible routine rejects, it publishes the old state,
  which is `Exact` for the pre-configuration; the general driver then has a run from it, and every run
  ends `Exact` for the post-configuration within the costed bound.

The reducible input and the irreducible configuration are tied by `FlowRep`: the irreducible
configuration read through `enc` is the reducible input. -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF ReducibleFlow.Formal
open LNF.Reducible (CollapseInputs ConfigurationState MaintainedState reversePreorder
  ValidInput collapseGraph)

universe u
variable {V : Type u} [DecidableEq V]

section
variable {C C' : NConf Nat} {verts O Oc : List Nat} {x y : Nat}

/-- **Delegation, insertion.** -/
theorem delegation_insert (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)))
    (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : LNF.Reducible.MaintainedInvariant before.input before.loops)
    (source target : V) (moved : Option (List V))
    (contract : LNF.Reducible.InsertionReportContract before.input current source target moved)
    (hu : HUreducible (collapseGraph current) none)
    (enc : V → Nat) (dec : Nat → V) (hdec : ∀ v, dec (enc v) = v)
    (R : FlowRep current enc (Flow.ofConfiguration C' verts))
    (registered : ∀ v, v ∈ current.vertices) (nodup : current.vertices.Nodup)
    (hO : O = (reversePreorder current).map enc) :
    Exact C' verts O (lstateOf current enc dec
      (LNF.Reducible.insertReportedClient before current oldRegistered oldUnique oldInvariant.1
        source target moved contract).snapshot.loops) :=
  exact_of_forest C' verts O edgeIn parentIn memO sort current enc dec hdec R registered nodup hO _
    (((LNF.Reducible.insert_correct before current oldValid valid oldRegistered oldUnique
      oldInvariant source target moved contract).1 hu).2.2.1).1

/-- **Delegation, deletion.** -/
theorem delegation_delete (edgeIn : ∀ a b, C'.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C'.jungle.parent y = some p → p ∈ verts)
    (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C'.jungle.pre (some b) < C'.jungle.pre (some a)))
    (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : LNF.Reducible.MaintainedInvariant before.input before.loops)
    (source target : V) (edge : before.input.edge source target = true) (moved : Option (List V))
    (contract : LNF.Reducible.DeletionReportContract before.input current source target moved)
    (hu : HUreducible (collapseGraph current) none)
    (enc : V → Nat) (dec : Nat → V) (hdec : ∀ v, dec (enc v) = v)
    (R : FlowRep current enc (Flow.ofConfiguration C' verts))
    (registered : ∀ v, v ∈ current.vertices) (nodup : current.vertices.Nodup)
    (hO : O = (reversePreorder current).map enc) :
    Exact C' verts O (lstateOf current enc dec
      (LNF.Reducible.removeReportedClient before current oldValid valid oldRegistered oldUnique
        oldInvariant source target edge moved contract).snapshot.loops) :=
  exact_of_forest C' verts O edgeIn parentIn memO sort current enc dec hdec R registered nodup hO _
    (((LNF.Reducible.delete_correct before current oldValid valid oldRegistered oldUnique
      oldInvariant source target edge moved contract).1 hu).2.2.1).1

/-- **Fallback switch, insertion.**  A rejected reducible insertion publishes the old state, which is
`Exact` for the pre-configuration; the general driver has a run from it, and every run ends `Exact` for
the post-configuration within the costed bound. -/
theorem fallback_insert (D : P3Set C C' verts O Oc) (B : IncBackend C C' x y)
    (nex : ¬ C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts) (vnd : verts.Nodup) (P W : Nat)
    (hP : ∀ w ∈ verts, prk C.jungle verts w < P) (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : LNF.Reducible.MaintainedInvariant before.input before.loops)
    (source target : V) (moved : Option (List V))
    (contract : LNF.Reducible.InsertionReportContract before.input current source target moved)
    (nhu : ¬ HUreducible (collapseGraph current) none)
    (enc : V → Nat) (dec : Nat → V) (hdec : ∀ v, dec (enc v) = v)
    (Rold : FlowRep before.input enc (Flow.ofConfiguration C verts))
    (hOc : Oc = (reversePreorder before.input).map enc) :
    (LNF.Reducible.insertReportedClient before current oldRegistered oldUnique oldInvariant.1
        source target moved contract).accepted = false ∧
    (LNF.Reducible.insertReportedClient before current oldRegistered oldUnique oldInvariant.1
        source target moved contract).snapshot = before ∧
    Exact C verts Oc (lstateOf before.input enc dec before.loops) ∧
    ((∃ Rmax s₁ k, IncCostI C C' verts O Oc x y P W Rmax (lstateOf before.input enc dec before.loops)
        s₁ k) ∧
      ∀ Rmax s₁ k, IncCostI C C' verts O Oc x y P W Rmax
        (lstateOf before.input enc dec before.loops) s₁ k → Exact C' verts O s₁ ∧
          k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W
            Rmax) := by
  have rej := (LNF.Reducible.insert_correct before current oldValid valid oldRegistered oldUnique
    oldInvariant source target moved contract).2 nhu
  have ex0 : Exact C verts Oc (lstateOf before.input enc dec before.loops) :=
    exact_of_forest C verts Oc D.edgeIn' D.parentIn' D.memOc D.sortc before.input enc dec hdec Rold
      oldRegistered oldUnique hOc before.loops oldInvariant.1
  exact ⟨rej.1, rej.2, ex0, inc_correct_costedI D B nex xv yv vnd P W hP hP' _ ex0⟩

/-- **Fallback switch, deletion.**  A rejected reducible deletion is a reported tree-edge deletion; it
publishes the old (exact) state, and the general driver replays the deletion from it. -/
theorem fallback_delete {top : Option Nat} (D : P3Set C C' verts O Oc)
    (B : DecBackend C C' x y top) (ex : C.edge x y) (xv : x ∈ verts) (yv : y ∈ verts)
    (childIn : ∀ u p, C.jungle.parent u = some p → p ∈ verts → u ∈ verts) (vnd : verts.Nodup)
    (P W : Nat) (hP : ∀ w ∈ verts, prk C.jungle verts w < P)
    (hP' : ∀ w ∈ verts, prk C'.jungle verts w < P)
    (before : ConfigurationState V) (current : CollapseInputs V)
    (oldValid : ValidInput before.input) (valid : ValidInput current)
    (oldRegistered : ∀ v, v ∈ before.input.vertices) (oldUnique : before.input.vertices.Nodup)
    (oldInvariant : LNF.Reducible.MaintainedInvariant before.input before.loops)
    (source target : V) (edge : before.input.edge source target = true) (moved : Option (List V))
    (contract : LNF.Reducible.DeletionReportContract before.input current source target moved)
    (nhu : ¬ HUreducible (collapseGraph current) none)
    (enc : V → Nat) (dec : Nat → V) (hdec : ∀ v, dec (enc v) = v)
    (Rold : FlowRep before.input enc (Flow.ofConfiguration C verts))
    (hOc : Oc = (reversePreorder before.input).map enc) :
    (LNF.Reducible.removeReportedClient before current oldValid valid oldRegistered oldUnique
        oldInvariant source target edge moved contract).accepted = false ∧
    (LNF.Reducible.removeReportedClient before current oldValid valid oldRegistered oldUnique
        oldInvariant source target edge moved contract).snapshot = before ∧
    (∃ nodes, moved = some nodes ∧ before.input.jungle.realTreeEdge source target) ∧
    Exact C verts Oc (lstateOf before.input enc dec before.loops) ∧
    ((∃ Rmax s₁ k, DecCostI C C' verts O Oc x y top P W Rmax
        (lstateOf before.input enc dec before.loops) s₁ k) ∧
      ∀ Rmax s₁ k, DecCostI C C' verts O Oc x y top P W Rmax
        (lstateOf before.input enc dec before.loops) s₁ k → Exact C' verts O s₁ ∧
          k ≤ driverBound verts.length (edgeCount C' verts) (recSize (KK C' verts O) verts O) P W
            Rmax) := by
  have rej := (LNF.Reducible.delete_correct before current oldValid valid oldRegistered oldUnique
    oldInvariant source target edge moved contract).2 nhu
  have ex0 : Exact C verts Oc (lstateOf before.input enc dec before.loops) :=
    exact_of_forest C verts Oc D.edgeIn' D.parentIn' D.memOc D.sortc before.input enc dec hdec Rold
      oldRegistered oldUnique hOc before.loops oldInvariant.1
  exact ⟨rej.1, rej.2.1, rej.2.2, ex0,
    dec_correct_costedI D B ex xv yv childIn vnd P W hP hP' _ ex0⟩

end

end LNF.Irreducible
