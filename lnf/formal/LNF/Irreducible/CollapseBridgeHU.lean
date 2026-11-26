module

public import LNF.Irreducible.CollapseBridgeRun
public import LNF.Reducible.Completeness

public section

/-! L09: the irreducible marking collapse types a vertex `IRREDUCIBLE` exactly when the (augmented)
flow graph is not Hecht--Ullman reducible, by composing `collapse_bridge` with the reducible paper's
rejection exactness `collapse_rejection_iff_not_hu` (`irred:def:collapse`, `irred:inline:reducible_delegation`,
`red:inline:fallback_switch`). -/

set_option autoImplicit false

namespace LNF.Irreducible

open LNF
open LNF.Reducible (CollapseInputs reversePreorder ValidInput collapseGraph)
open ReducibleFlow.Formal (HUreducible)

universe u
variable {V : Type u} [DecidableEq V]

/-- **Irreducible loop present iff the graph is not Hecht--Ullman reducible**: the irreducible
marking collapse of the bridged flow has an `IRREDUCIBLE` vertex exactly when the reducible
collapse rejects, i.e. exactly when the augmented graph is not HU-reducible. -/
theorem irreducible_typ_iff_not_hu (I : CollapseInputs V) (valid : ValidInput I)
    (enc : V → Nat) (G : Flow) (R : FlowRep I enc G)
    (registered : ∀ v, v ∈ I.vertices) (nodup : I.vertices.Nodup) :
    (∃ v ∈ I.vertices,
      (collapse (G) ((reversePreorder I).map enc)).typ (enc v) = .irreducible) ↔
      ¬ HUreducible (collapseGraph I) none :=
  (collapse_bridge I enc G R registered nodup).1.symm.trans
    (LNF.Reducible.collapse_rejection_iff_not_hu I valid registered nodup)

/-- The reducible specialization when the graph is HU-reducible: the reducible collapse succeeds and
agrees pointwise with the irreducible construction, which then has no `IRREDUCIBLE` vertex. -/
theorem reducible_agreement (I : CollapseInputs V) (valid : ValidInput I)
    (enc : V → Nat) (G : Flow) (R : FlowRep I enc G)
    (registered : ∀ v, v ∈ I.vertices) (nodup : I.vertices.Nodup)
    (hu : HUreducible (collapseGraph I) none) :
    ∃ rs, LNF.Reducible.collapse I = some rs ∧
      (∀ v, (collapse (G) ((reversePreorder I).map enc)).rho (enc v) =
        enc (rs.owner v)) ∧
      (∀ v, (collapse (G) ((reversePreorder I).map enc)).hdr (enc v) =
        (rs.headers v).map enc) ∧
      (∀ v, (collapse (G) ((reversePreorder I).map enc)).typ (enc v) =
        tmap (rs.types v)) ∧
      (∀ v ∈ I.vertices,
        (collapse (G) ((reversePreorder I).map enc)).typ (enc v) ≠
          .irreducible) := by
  obtain ⟨rs, hrs⟩ := (LNF.Reducible.j_reducible_iff_augmented_hu I valid registered nodup).mpr hu
  obtain ⟨a, b, c, _, _⟩ := (collapse_bridge I enc G R registered nodup).2 rs hrs
  refine ⟨rs, hrs, a, b, c, fun v _ e => ?_⟩
  have := c v
  rw [e] at this
  cases hr : rs.types v <;> simp [tmap, hr] at this

end LNF.Irreducible
