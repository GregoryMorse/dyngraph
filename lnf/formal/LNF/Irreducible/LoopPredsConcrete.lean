module

import LNF.Irreducible.Collectors
public import LNF.Irreducible.Propagate
import LNF.Irreducible.LocalizationStatements
import LNF.Irreducible.ForestInvariants

public section

/-! Discharging `loopPreds_ofState_pred_absorbed_external`'s `recInv` hypothesis from the real
collapse construction (`alg:inc-driver`'s remaining gap (1b)): `records_exact` already proves,
for any header `g` of the actual collapsed state, exactly the "external real predecessor of a
local member is recorded there" invariant `recInv` needs -- modulo matching
`Flow.ofConfiguration`'s Bool-wrapped `edge`/`anc` fields against the configuration's own
`C.edge`/`C.jungle.Anc`, which `localBody_ofConfiguration` below bridges. -/

set_option autoImplicit false

namespace LNF.Irreducible

open ReducibleFlow.Formal LNF

/-- `LocalBody` is indifferent to going through `Flow.ofConfiguration`'s `Bool`-wrapped
`edge`/`anc` fields instead of the configuration's own `Prop`-valued ones. -/
theorem localBody_ofConfiguration (C : NConf Nat) (verts : List Nat) (h u : Nat) :
    LNF.LocalBody (fun a b => (Flow.ofConfiguration C verts).edge a b = true)
        (fun v => (Flow.ofConfiguration C verts).anc h v = true) h u ↔
      LNF.LocalBody C.edge (C.jungle.Anc h) h u := by
  have edgeEq : (fun a b => (Flow.ofConfiguration C verts).edge a b = true) = C.edge := by
    funext a b
    unfold Flow.ofConfiguration
    simp
  have ancEq : (fun v => (Flow.ofConfiguration C verts).anc h v = true) = C.jungle.Anc h := by
    funext v
    exact propext (ofConfiguration_anc C verts h v)
  rw [edgeEq, ancEq]

/-- The records invariant `loopPreds_ofState_pred_absorbed_external`'s `recInv` needs, discharged
from the actual collapse construction: an external real predecessor of any local member of a
header's body is recorded there. -/
theorem recInv_of_collapse (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {g : Nat} (gO : g ∈ O) (w e : Nat) (notg : e ≠ g)
    (edge : (Flow.ofConfiguration C verts).edge w e = true)
    (ext : ¬ (Flow.ofConfiguration C verts).anc g w = true)
    (mem : LNF.LocalBody (fun a b => (Flow.ofConfiguration C verts).edge a b = true)
      (fun v => (Flow.ofConfiguration C verts).anc g v = true) g e) :
    (w, e) ∈ (collapse (Flow.ofConfiguration C verts) O).ent g := by
  rw [(records_exact C verts edgeIn parentIn memO sort gO).1]
  rw [localBody_ofConfiguration] at mem
  simp only [Flow.ofConfiguration, decide_eq_true_eq] at edge
  rw [ofConfiguration_anc] at ext
  exact ⟨notg, mem, edge, ext⟩

/-- `loopPreds_ofState_pred_absorbed_external`'s `memX` hypothesis, discharged from the real
header assignment: whatever `g` the actual collapse assigns `w` as its committed header, `w` is
a `LocalBody` member there (`alg:inc-driver`'s remaining gap (1), the `memX` half). -/
theorem memX_of_collapse (C : NConf Nat) (verts : List Nat)
    (edgeIn : ∀ a b, C.edge a b → a ∈ verts ∧ b ∈ verts)
    (parentIn : ∀ y p, y ∈ verts → C.jungle.parent y = some p → p ∈ verts)
    {O : List Nat} (memO : ∀ v, v ∈ O ↔ v ∈ verts)
    (sort : O.Pairwise (fun a b => C.jungle.pre (some b) < C.jungle.pre (some a)))
    {w g : Nat} (wO : w ∈ O)
    (hdrEq : (collapse (Flow.ofConfiguration C verts) O).hdr w = some g) :
    LNF.LocalBody (fun a b => (Flow.ofConfiguration C verts).edge a b = true)
      (fun v => (Flow.ofConfiguration C verts).anc g v = true) g w := by
  rw [localBody_ofConfiguration]
  exact ((hdr_innermost C verts edgeIn parentIn memO sort wO).2 g hdrEq).2.1

end LNF.Irreducible
